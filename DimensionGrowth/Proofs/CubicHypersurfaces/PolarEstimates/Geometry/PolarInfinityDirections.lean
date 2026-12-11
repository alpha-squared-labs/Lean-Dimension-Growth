/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Statements.Polars
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil

/-! For the polar complete intersection, separate the singular cone,
the Hessian kernel, and nonzero proportionality to the gradient.
The small and large fibre bounds use the same incidence in the
original displacement and point coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [IsAlgClosed k] [CharZero k] in
theorem polarInfinity_scalar [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {x h : Vec k n} (hx : x∈polarInfinity F h) (out : x∉singularCone F) :
    eval x F=0 ∧ 0<(hessian F x).rank ∧ ∃ c : k, hessian F x *ᵥ h=c • gradientAt F x := by
  let B := jacobian (![polar F h,F] : Fin 2 → Poly k n) x
  have onF : eval x F=0 := hx.1 1
  have grad : gradientAt F x≠0 := fun z ↦ out ⟨onF,fun i ↦ congrFun z i⟩
  have nz : hessian F x *ᵥ x ≠ 0 := by
    rw [cubicHessian_mul_self hom]
    exact smul_ne_zero (NeZero.ne (2:k)) grad
  have positive : 0<(hessian F x).rank := by
    rw [←Matrix.finrank_range_mulVecLin]
    exact (finrank_pos_iff_exists_ne_zero (R:=k)).mpr
      ⟨⟨_,⟨x,rfl⟩⟩,fun z ↦ nz (congrArg Subtype.val z)⟩
  have zeroRow : B.row 0=hessian F x *ᵥ h := by
    change gradientAt (polar F h) x=_
    have rows := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.1
    rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
    ext i
    change eval x (pderiv i (polar F h))=_
    rw [rows]
    simp [linForm,Matrix.mulVec,dotProduct]
    rfl
  refine ⟨onF,positive,?_⟩
  by_contra! no
  have independent : LinearIndependent k B.row := linearIndependent_fin2.mpr
    ⟨grad,fun c eq ↦ no c (zeroRow ▸ eq.symm)⟩
  have ranks := B.finrank_span_range_row
  rw [finrank_span_eq_card independent,Fintype.card_fin] at ranks
  have small : B.rank<2 := hx.2
  omega

private def polarShiftMap (k : Type) [Field k] (n : ℕ) : Fin (n+n) → Poly k ((n+n)+1) :=
  Fin.append (fun i : Fin n ↦ X ((i.castAdd n).castAdd 1) +
    X ((0 : Fin 1).natAdd (n+n)) * X ((i.natAdd n).castAdd 1))
    (fun i : Fin n ↦ X ((i.natAdd n).castAdd 1))

omit [IsAlgClosed k] [CharZero k] in
private theorem polarShiftMap_values (h x : Vec k n) (t : k) :
    (fun i ↦ eval (Fin.append (Fin.append h x) (fun _ : Fin 1 ↦ t)) (polarShiftMap k n i)) =
      Fin.append (h+t • x) x := by
  funext i
  cases i using Fin.addCases <;> simp only [polarShiftMap,Fin.append_left,Fin.append_right,
    map_add,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

omit [IsAlgClosed k] [CharZero k] in
private theorem kernelPair_iff (F : Poly k n) (h x : Vec k n) :
    Fin.append h x∈polarKernelPairs F ↔
      eval x F=0 ∧ 0<(hessian F x).rank ∧ hessian F x *ᵥ h=0 := by
  simp only [polarKernelPairs,Set.mem_ofPred_eq,
    show back (Fin.append h x)=x from funext (Fin.append_right h x),
    show front (Fin.append h x)=h from funext (Fin.append_left h x)]

/-- A fibre above the singular-cone dimension costs one displacement
condition. No condition on the vertex dimension is required. -/
theorem polarInfinity_firstCodim {F : Poly k n} (hom : F.IsHomogeneous 3)
    {e : ℕ} (sing : affineDim (singularCone F)≤e) (hn : 1≤n) :
    codimAtLeast {h | ↑(e+1) ≤ affineDim (polarInfinity F h)} 1 := by
  classical
  let K := polarKernelPairs F
  let Z := parametrizedImage K (polarShiftMap k n)
  obtain ⟨b,hb⟩ := polarKernelPairs_complexity hom
  let m := Finset.univ.sup (fun i ↦ (polarShiftMap k n i).totalDegree)
  obtain ⟨a,complex⟩ := parametrizedImage_complexity (n+n) 1 (n+n) b m
  have cz : complexity Z a := complex k _ _ hb (fun i ↦
    Finset.le_sup (f:=fun j ↦ (polarShiftMap k n j).totalDegree) (Finset.mem_univ i))
  have up := affineDim_le_of_dimAtMost (polarKernelPairs_dimension hom sing)
  have bound := (parametrizedImage_dimension K (polarShiftMap k n)).trans (add_le_add_left up 1)
  have dZ : dimAtMost Z ((n-1+(e+1):ℕ):ℤ) := dimAtMost_of_affineDim_le _ (bound.trans_eq (by
    exact_mod_cast (show e+(n-1)+1=n-1+(e+1) by omega)))
  obtain ⟨_,cover⟩ := largeFibreCover n n a (n-1) e
  obtain ⟨Y,_,dimY,includes⟩ := cover k Z cz dZ
  refine Or.inr ⟨hn,(affineDim_mono (T:=Y) ?_).trans (affineDim_le_of_dimAtMost dimY)⟩
  intro h big
  apply includes
  intro small
  have inc : polarInfinity F h ⊆ singularCone F ∪ {x | Fin.append h x∈Z} := by
    intro x hx
    by_cases s : x∈singularCone F
    · exact Or.inl s
    obtain ⟨onF,rank,c,eq⟩ := polarInfinity_scalar hom hx s
    let t := c/2
    let u := h-t • x
    have ku : Fin.append u x∈K := (kernelPair_iff ..).mpr ⟨onF,rank,by
      change hessian F x *ᵥ (h-t • x)=0
      rw [mulVec_sub,mulVec_smul,cubicHessian_mul_self hom,eq,smul_smul,
        show t*(2:k)=c by dsimp [t];ring,sub_self]⟩
    exact Or.inr ⟨Fin.append u x,ku,fun _ ↦ t,(polarShiftMap_values u x t).trans
      (by rw [show u+t • x=h from sub_add_cancel ..])⟩
  have thin := affineDim_le_of_dimAtMost (dimAtMost_subset inc
    (dimAtMost_union (dimAtMost_of_affineDim_le _ sing) small))
  have impossible : e+1 ≤ e := by exact_mod_cast big.trans thin
  omega

/-- Once the fibre has dimension at least e+t with t≥2, the nonzero
scalar stratum is too small. The remaining kernel incidence costs t+1
conditions in the original displacement. -/
theorem polarInfinity_higherCodim {F : Poly k n} (hom : F.IsHomogeneous 3) {e t : ℕ}
    (sing : affineDim (singularCone F)≤e) (jump : 2≤t) (fit : t+1≤n) :
    codimAtLeast {h | ↑(e+t)≤affineDim (polarInfinity F h)} (t+1) := by
  let K := polarKernelPairs F
  obtain ⟨a,ck⟩ := polarKernelPairs_complexity hom
  let s := e+t-1
  have eq : n-(t+1)+(s+1)=e+(n-1) := by dsimp [s];omega
  obtain ⟨_,cover⟩ := largeFibreCover n n a (n-(t+1)) s
  obtain ⟨Y,_,dimY,includes⟩ := cover k K ck (eq.symm ▸ polarKernelPairs_dimension hom sing)
  refine Or.inr ⟨fit,(affineDim_mono (T:=Y) ?_).trans (affineDim_le_of_dimAtMost dimY)⟩
  intro h big
  apply includes
  intro kernel
  let P := {x | ∃ c : k, c≠0 ∧ hessian F h *ᵥ x=c • gradientAt F x}
  have inc : polarInfinity F h ⊆ singularCone F ∪ (P ∪ {x | Fin.append h x∈K}) := by
    intro x hx
    by_cases s : x∈singularCone F
    · exact Or.inl s
    obtain ⟨onF,rank,c,eq⟩ := polarInfinity_scalar hom hx s
    by_cases z : c=0
    · exact Or.inr (Or.inr ((kernelPair_iff ..).mpr ⟨onF,rank,by simpa [z] using eq⟩))
    · exact Or.inr (Or.inl ⟨c,z,(cubicHessian_mul_swap hom h x).trans eq⟩)
  have base : e+1≤s := by dsimp [s];omega
  have dimP := (proportionalCubicGradients_dimension hom h).trans (add_le_add_left sing 1)
  have small := dimAtMost_union (dimAtMost_of_affineDim_le _ (sing.trans (by exact_mod_cast (show e≤s by omega))))
    (dimAtMost_union (dimAtMost_of_affineDim_le P (dimP.trans (by exact_mod_cast base))) kernel)
  have impossible : e+t≤s := by exact_mod_cast big.trans (affineDim_le_of_dimAtMost (dimAtMost_subset inc small))
  dsimp [s] at impossible
  omega

end DimensionGrowth
