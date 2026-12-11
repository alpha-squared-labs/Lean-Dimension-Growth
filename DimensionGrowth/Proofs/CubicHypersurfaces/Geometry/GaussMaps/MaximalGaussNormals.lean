/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalCubicGaussFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection

/-! Dimension of the actual normals of the maximal Gauss fibres. The
incidence over a proper cut of the cubic includes all representatives of
each such fibre. The count uses affine dimensions throughout. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {F : Poly k n}

omit [IsAlgClosed k] in
private theorem gaussDirection_scale (F : Poly k n) (v : Vec k n) {a : k} (nz : a≠0) :
    cubicGaussDirection F (a • v)=cubicGaussDirection F v := by
  ext x
  constructor
  · rintro ⟨onF,c,nc,grad⟩
    exact ⟨onF,c*a,mul_ne_zero nc nz,by rwa [←smul_smul]⟩
  · rintro ⟨onF,c,nc,grad⟩
    exact ⟨onF,c/a,div_ne_zero nc nz,by rwa [smul_smul,div_mul_cancel₀ _ nz]⟩

/-- When the ambient vector dimension is five above the affine singular
dimension, the nonzero normals of maximal fibres have affine cone
dimension at most three, or projective dimension at most two. -/
theorem maximalGaussNormals_dimension (hom : F.IsHomogeneous 3) (irr : Irreducible F) {e : ℕ}
    (ambient : n=e+5) (sing : dimAtMost (singularCone F) e) (smallVertex : n-effective F<e) :
    dimAtMost {v : Vec k n | v≠0 ∧ ¬dimAtMost (cubicGaussDirection F v) e} 3 := by
  classical
  obtain ⟨H,proper,vanish⟩ := maximalGaussFibre_properPolarCut hom irr sing smallVertex
  let U : Chart k n := ⟨[F,H],[]⟩
  have on (x : Vec k n) : x∈U.carrier ↔ eval x F=0 ∧ eval x H=0 := by simp [U,Chart.carrier]
  have size : dimAtMost U.carrier (n-2:ℕ) := by
    rcases U.carrier.eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    obtain ⟨s,eq,bd⟩ := properIntersection_dimension F H irr proper U.carrier nonempty
      (fun x hx ↦ ((on x).mp hx).1) (fun x hx ↦ ((on x).mp hx).2)
    exact Or.inr ⟨s,eq,by omega⟩
  let c : Poly k (n+1) := X ((0 : Fin 1).natAdd n)
  let Q : Fin (n+n) → Poly k (n+1) := Fin.append
    (fun i ↦ c * rename (Fin.castAdd 1) (pderiv i F)) (fun i : Fin n ↦ X (i.castAdd 1))
  let Z := parametrizedImage U.carrier Q
  have out (x : Vec k n) (a : k) :
      (fun i ↦ eval (Fin.append x (fun _ : Fin 1 ↦ a)) (Q i))=Fin.append (a • gradientAt F x) x := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [Q,c,Fin.append_left,map_mul,eval_X,Fin.append_right,eval_rename,Pi.smul_apply,smul_eq_mul]
      rw [show (Fin.append x fun _ : Fin 1 ↦ a) ∘ Fin.castAdd 1=x from funext (Fin.append_left x _)]
      rfl
    | right i => simp only [Q,Fin.append_right,eval_X,Fin.append_left]
  obtain ⟨b,bounded⟩ := U.exists_bound
  let B := n+b+1
  let m := Finset.univ.sup fun i ↦ (Q i).totalDegree
  obtain ⟨s,images⟩ := parametrizedImage_complexity n 1 (n+n) B m
  have comp : complexity Z s := images k U.carrier Q (Chart.complexity_carrier bounded)
    (fun i ↦ Finset.le_sup (f:=fun j ↦ (Q j).totalDegree) (Finset.mem_univ i))
  have dz : dimAtMost Z ((3+(e+1):ℕ):ℤ) := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension U.carrier Q).trans ((add_le_add_left (affineDim_le_of_dimAtMost size) 1).trans
      (le_of_eq (by exact_mod_cast (show n-2+1=3+(e+1) by omega))))
  obtain ⟨_,cover⟩ := largeFibreCover n n s 3 e
  obtain ⟨W,_,dw,includeLarge⟩ := cover k Z comp dz
  apply dimAtMost_subset (T:=W) _ dw
  rintro v ⟨nv,big⟩
  apply includeLarge
  intro thin
  apply big (dimAtMost_subset _ thin)
  rintro x ⟨onF,a,nz,grad⟩
  have active : gradientAt F x ≠0 := by rw [grad]; exact smul_ne_zero nz nv
  have hx : x∈U.carrier := (on x).mpr ⟨onF,vanish x active (by rwa [grad,gaussDirection_scale F v nz])⟩
  refine ⟨x,hx,fun _ ↦ a⁻¹,(out x a⁻¹).trans ?_⟩
  rw [grad,smul_smul,inv_mul_cancel₀ nz,one_smul]

end DimensionGrowth
