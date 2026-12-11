/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointEndpointChart
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Decomposition of the full singular cone of the homogenized midpoint
intersection. On the hyperplane at infinity the polar singular incidence
controls the cone. Off it, only one scalar is lost in returning from the
affine endpoint chart to the cone. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

private theorem midpoint_degree (hom : F.IsHomogeneous 3) (h : Vec k n) (i : Fin 2) :
    (midpoint F h i).IsHomogeneous ((i.val+1)+1) := by
  let z := X (R:=k) (Fin.last n)
  let l := fun j ↦ eval h (pderiv j F)/4
  have sq : (z^2).IsHomogeneous 2 := isHomogeneous_X_pow ..
  have lin : (linForm l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
  fin_cases i
  · exact (cubicPolar_homogeneous hom h).rename_isHomogeneous.add (sq.C_mul _)
  · exact hom.rename_isHomogeneous.add (lin.rename_isHomogeneous.mul sq)

private theorem midpointSingular_smul (hom : F.IsHomogeneous 3) (h : Vec k n) (s : k)
    {z : Vec k (n+1)} (hz : z∈singularCI (midpoint F h)) : s • z ∈ singularCI (midpoint F h) := by
  let M := jacobian (midpoint F h) z
  let N := jacobian (midpoint F h) (s • z)
  have rows (i : Fin 2) : N.row i=s^(i.val+1) • M.row i := by
    funext j
    exact (show (pderiv j (midpoint F h i)).IsHomogeneous (i.val+1) from
      (midpoint_degree hom h i).pderiv).eval_smul s z
  refine ⟨fun i ↦ by rw [(midpoint_degree hom h i).eval_smul,hz.1 i,mul_zero],?_⟩
  have spans : Submodule.span k (Set.range N.row) ≤ Submodule.span k (Set.range M.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [rows]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have dim := Submodule.finrank_mono spans
  rw [N.finrank_span_range_row,M.finrank_span_range_row] at dim
  exact dim.trans_lt hz.2

/-- Every singular point of the full midpoint cone at infinity is a
singular point of the polar intersection, in the original coordinates. -/
theorem midpointSingular_atInfinity [Infinite k] (F : Poly k n) (h y : Vec k n)
    (sing : Fin.append y (0 : Vec k 1) ∈ singularCI (midpoint F h)) : y∈polarInfinity F h := by
  let T : Fin 2 → Poly k n := ![polar F h,F]
  have boundary (i : Fin 2) : freezeTrailing (0 : Vec k 1) (midpoint F h i)=T i := by
    apply MvPolynomial.funext
    intro x
    rw [eval_freezeTrailing]
    have last : Fin.append x (0 : Vec k 1) (Fin.last n)=0 := Fin.append_right x (0 : Vec k 1) 0
    have front : Fin.append x (0 : Vec k 1) ∘ Fin.castAdd 1 = x := funext (Fin.append_left x (0 : Vec k 1))
    fin_cases i <;> simp [midpoint,T,eval_rename,front,last]
  let J := jacobian (midpoint F h) (Fin.append y (0 : Vec k 1))
  have cols : J.submatrix id (Fin.castAdd 1) = jacobian T y := by
    ext i j
    change eval (Fin.append y (0 : Vec k 1)) (pderiv (j.castAdd 1) (midpoint F h i))=eval y (pderiv j (T i))
    rw [←boundary, pderiv_freezeTrailing_first,eval_freezeTrailing]
  refine ⟨fun i ↦ ?_,?_⟩
  · change eval y (T i)=0
    rw [←boundary,eval_freezeTrailing]
    exact sing.1 i
  · change (jacobian T y).rank<2
    rw [←cols]
    exact (J.rank_submatrix_le ..).trans_lt sing.2

/-- A bound d in the original endpoint chart and a bound d+1 on the
polar cone at infinity give a bound d+1 on the entire midpoint cone. -/
theorem midpointSingular_dimension_of_charts [Infinite k] (hom : F.IsHomogeneous 3) (h : Vec k n) {d : ℕ}
    (infty : dimAtMost (polarInfinity F h) (d+1:ℕ))
    (chart : dimAtMost {x | Fin.append (x+(2:k)⁻¹ • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)} d) :
    dimAtMost (singularCI (midpoint F h)) (d+1:ℕ) := by
  let t := (2:k)⁻¹
  let S := {x | Fin.append (x+t • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)}
  let Q : Fin (n+1) → Poly k (n+0) := Fin.append (fun i : Fin n ↦ X (i.castAdd 0)) (fun _ : Fin 1 ↦ 0)
  let p : Poly k (n+1) := X ((0:Fin 1).natAdd n)
  let P : Fin (n+1) → Poly k (n+1) :=
    Fin.append (fun i : Fin n ↦ p * (X (i.castAdd 1) + C (t*h i))) (fun _ : Fin 1 ↦ p)
  have bdy : dimAtMost (parametrizedImage (polarInfinity F h) Q) (d+1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension _ Q).trans (by simpa using affineDim_le_of_dimAtMost infty)
  have openSize : dimAtMost (parametrizedImage S P) (d+1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension _ P).trans (by simpa using add_le_add_left (affineDim_le_of_dimAtMost chart) 1)
  apply dimAtMost_subset _ (dimAtMost_union bdy openSize)
  intro z hz
  let y := z ∘ Fin.castAdd 1
  let c := z ((0:Fin 1).natAdd n)
  have put : Fin.append y (fun _ : Fin 1 ↦ c)=z := by
    have back : (fun _ : Fin 1 ↦ c)=z ∘ Fin.natAdd n := funext fun i ↦
      congrArg (z ∘ Fin.natAdd n) (Subsingleton.elim 0 i)
    rw [back]
    exact Fin.append_castAdd_natAdd
  by_cases zero : c=0
  · have inf : Fin.append y (0 : Vec k 1)=z := by
      change Fin.append y (fun _ : Fin 1 ↦ (0:k))=z
      simpa only [zero] using put
    refine Or.inl ⟨y,midpointSingular_atInfinity F h y (inf.symm ▸ hz),Fin.elim0,?_⟩
    rw [←inf]
    funext i
    cases i using Fin.addCases <;> simp only [Q,Fin.append_left,Fin.append_right,eval_X,map_zero,Pi.zero_apply]
  · let x := c⁻¹ • y-t • h
    have first : x+t • h=c⁻¹ • y := sub_add_cancel ..
    have slice : Fin.append (x+t • h) (1 : Vec k 1)=c⁻¹ • z := by
      rw [first,←put]
      funext i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul,
        Pi.one_apply,inv_mul_cancel₀ zero]
    have hx : x∈S := by
      change Fin.append (x+t • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)
      rw [slice]
      exact midpointSingular_smul hom h c⁻¹ hz
    refine Or.inr ⟨x,hx,fun _ ↦ c,?_⟩
    rw [←put]
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [P,p,Fin.append_left,Fin.append_right,map_mul,map_add,eval_X,eval_C]
      change c*((c⁻¹*y j-t*h j)+t*h j)=y j
      rw [sub_add_cancel,mul_inv_cancel_left₀ zero]
    | right j => simp only [P,p,Fin.append_right,eval_X]

/-- In codimension four, a smooth exceptional displacement h must have
a large polar fibre, Hessian rank at most four, or a large fibre over
its own Gauss value. All dimensions use the affine cones. -/
theorem exceptionalMidpoint_smooth_alternatives [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) {b : ℕ} (ambient : n=b+6) (sing : dimAtMost (singularCone F) (b+1:ℕ))
    (h : Vec k n) (smooth : gradientAt F h≠0) (exceptional : h∈exceptionalT F b) :
    ¬ dimAtMost (polarInfinity F h) (b+2:ℕ) ∨ (hessian F h).rank≤4 ∨
      ¬ dimAtMost (cubicGaussDirection F (gradientAt F h)) (b+1:ℕ) := by
  by_contra! all
  have chart := midpointSingularChart_dimension hom h smooth sing all.2.2 (by omega)
  have full := affineDim_le_of_dimAtMost (midpointSingular_dimension_of_charts hom h all.1 chart)
  have impossible : b+3≤b+2 := by exact_mod_cast exceptional.2.trans full
  omega

/-- A proper polynomial cut on the inverse image of the maximal Gauss
fibres suffices for the first conclusion of `Claim.topShiftComponents`. All other
displacements are controlled by `Claim.codimFourShifts` and the singular cone. -/
theorem exceptionalMidpoint_dimension_of_gaussCut (cuts : Claim.codimFourShifts)
    {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n} (hn : 10≤n) (ambient : n=b+6)
    (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b)
    (H : Poly (Alg K) n) (proper : ¬ geometric F ∣ H)
    (vanish : ∀ h, eval h (geometric F)=0 → gradientAt (geometric F) h≠0 →
      ¬ dimAtMost (cubicGaussDirection (geometric F) (gradientAt (geometric F) h)) (b+1:ℕ) → eval h H=0) :
    dimAtMost (exceptionalT (geometric F) b) (n-2:ℕ) := by
  let G := geometric F
  obtain ⟨e,dim,arith⟩ := cod
  have se : e=b+1 := by omega
  have sd : dimAtMost (singularCone G) (b+1:ℕ) := Or.inr ⟨e,dim,by exact_mod_cast se.le⟩
  obtain ⟨hess,_,_,large⟩ := cuts K n b F hn ambient geo ⟨e,dim,arith⟩ vertexDim
  have convert {T : Set (Vec (Alg K) n)} {j : ℕ} (cc : codimAtLeast T j) (fit : n-j≤n-2) :
      dimAtMost T (n-2:ℕ) := by
    rcases cc with empty | ⟨_,le⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le T (le.trans (by exact_mod_cast fit))
  have dP := convert large (by omega)
  have dR := convert (hess 4).2 (by omega)
  let W := {h | eval h G=0 ∧ eval h H=0}
  have dW : dimAtMost W (n-2:ℕ) := by
    rcases W.eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    obtain ⟨r,eq,le⟩ := properIntersection_dimension G H geo.2 proper W nonempty
      (fun _ hh ↦ hh.1) (fun _ hh ↦ hh.2)
    exact Or.inr ⟨r,eq,by omega⟩
  have dS : dimAtMost (singularCone G) (n-2:ℕ) := Or.inr ⟨e,dim,by omega⟩
  apply dimAtMost_subset _ (dimAtMost_union dS (dimAtMost_union dP (dimAtMost_union dR dW)))
  intro h exceptional
  by_cases zero : gradientAt G h=0
  · exact Or.inl ⟨exceptional.1,fun i ↦ congrFun zero i⟩
  rcases exceptionalMidpoint_smooth_alternatives (geo.1.map _) ambient sd h zero exceptional with polar | rank | maxGauss
  · apply Or.inr (Or.inl ?_)
    let Z := polarInfinity G h
    have bounded := dimAtMost_of_affineDim_le Z ((affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ n))
    rcases bounded with empty | ⟨r,eq,_⟩
    · exact (polar (Or.inl empty)).elim
    have big : b+3≤r := by
      by_contra! small
      exact polar (Or.inr ⟨r,eq,by omega⟩)
    change ↑(b+3)≤affineDim Z
    rw [eq]
    exact_mod_cast big
  · exact Or.inr (Or.inr (Or.inl ⟨exceptional.1,rank⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨exceptional.1,vanish h exceptional.1 zero maxGauss⟩))

end DimensionGrowth
