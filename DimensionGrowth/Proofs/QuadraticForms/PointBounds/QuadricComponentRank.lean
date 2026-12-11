/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanGradient
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The rank of the quadric on the span of a maximal singular component.
Three isotropic points have a nonsingular Gram matrix on the original
coordinates. This detects rank at least three even for a degenerate quadric. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}

private theorem gramTriple (Z : Set (Vec k n)) (prime : (vanishingIdeal k Z).IsPrime)
    (Q : Mat k n) (sym : Q.IsSymm) (zero : ∀ x ∈ Z, quad Q x = 0)
    (active : ∃ x ∈ Submodule.span k Z, quad Q x ≠ 0) :
    ∃ u : Fin 3 → Vec k n, (∀ i, u i ∈ Z) ∧
      (Matrix.of (fun i j ↦ u i ⬝ᵥ Q *ᵥ u j)).det ≠ 0 := by
  classical
  let f (a : Vec k n) := dotProductEquiv k (Fin n) (Q *ᵥ a)
  obtain ⟨x,hx,y,hy,diff⟩ : ∃ x ∈ Z, ∃ y ∈ Z, x ⬝ᵥ Q *ᵥ y ≠ 0 := by
    by_contra! van
    have onSpan (a : Vec k n) (h : ∀ z ∈ Z, z ⬝ᵥ Q *ᵥ a = 0) :
        ∀ z ∈ Submodule.span k Z, z ⬝ᵥ Q *ᵥ a = 0 := by
      have incl : Submodule.span k Z ≤ (f a).ker := Submodule.span_le.mpr fun z hz ↦
        (dotProduct_comm _ _).trans (h z hz)
      exact fun z hz ↦ (dotProduct_comm _ _).trans (incl hz)
    obtain ⟨v,hv,nz⟩ := active
    exact nz (onSpan v (fun z hz ↦ sym.dotProduct_mulVec_comm.trans
      (onSpan z (fun a ha ↦ van a ha z hz) v hv)) v hv)
  let P (a : Vec k n) := linForm (Q *ᵥ a)
  have val (a z : Vec k n) : eval z (P a) = a ⬝ᵥ Q *ᵥ z := by
    change eval z (linForm (Q *ᵥ a)) = _
    simp only [linForm,map_sum,map_mul,eval_C,eval_X]
    exact (dotProduct_comm _ _).trans sym.dotProduct_mulVec_comm
  obtain ⟨z,hz,xz,yz⟩ : ∃ z ∈ Z, x ⬝ᵥ Q *ᵥ z ≠ 0 ∧ y ⬝ᵥ Q *ᵥ z ≠ 0 := by
    by_contra! van
    have h : P x * P y ∈ vanishingIdeal k Z := by
      intro z hz
      change eval z (P x * P y) = 0
      rw [map_mul,val,val]
      by_cases a : x ⬝ᵥ Q *ᵥ z = 0
      · exact mul_eq_zero_of_left a _
      · exact mul_eq_zero_of_right _ (van z hz a)
    rcases prime.mem_or_mem h with h | h
    · exact diff ((val x y).symm.trans (h _ hy))
    · exact diff (sym.dotProduct_mulVec_comm.trans ((val y x).symm.trans (h _ hx)))
  let u : Fin 3 → Vec k n := ![x,y,z]
  refine ⟨u,fun i ↦ by fin_cases i <;> first | exact hx | exact hy | exact hz,?_⟩
  have gram : (Matrix.of (fun i j ↦ u i ⬝ᵥ Q *ᵥ u j)).det =
      2 * (x ⬝ᵥ Q *ᵥ y) * (y ⬝ᵥ Q *ᵥ z) * (x ⬝ᵥ Q *ᵥ z) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply,show u 0 = x from rfl,show u 1 = y from rfl,show u 2 = z from rfl,
      show x ⬝ᵥ Q *ᵥ x = 0 from zero x hx,show y ⬝ᵥ Q *ᵥ y = 0 from zero y hy,
      show z ⬝ᵥ Q *ᵥ z = 0 from zero z hz]
    rw [sym.dotProduct_mulVec_comm (x := y) (y := x),sym.dotProduct_mulVec_comm (x := z) (y := y),
      sym.dotProduct_mulVec_comm (x := z) (y := x)]
    ring
  exact gram ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne (2:k)) diff) yz) xz

/-- A nonzero quadratic form vanishing on an irreducible set spanning S
has rank at least three on S. The lower bound is for the restriction,
with the whole radical retained in the original space. -/
theorem spanningQuadric_rank (Z : Set (Vec k n)) (prime : (vanishingIdeal k Z).IsPrime)
    (Q : Mat k n) (sym : Q.IsSymm) (zero : ∀ x ∈ Z, quad Q x = 0)
    (active : ∃ x ∈ Submodule.span k Z, quad Q x ≠ 0) :
    finrank k (restrictedMatrixRadical Q (Submodule.span k Z)) + 3 ≤ finrank k (Submodule.span k Z) := by
  obtain ⟨u,mem,det⟩ := gramTriple Z prime Q sym zero active
  let S := Submodule.span k Z
  let A := restrictedMatrixRadical Q S
  let G := Matrix.of (fun i j ↦ u i ⬝ᵥ Q *ᵥ u j)
  let f : S →ₗ[k] Vec k 3 := LinearMap.pi fun i ↦
    ((dotProductEquiv k (Fin n) (u i)).comp Q.mulVecLin).comp S.subtype
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).mpr
      (isUnit_iff_ne_zero.mpr det)) w
    let v : Fin 3 → S := fun i ↦ ⟨u i,Submodule.subset_span (mem i)⟩
    refine ⟨∑ j, a j • v j,?_⟩
    rw [map_sum]
    ext i
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ∑ j, a j * G i j = w i
    simpa only [mul_comm] using (show ∑ j, G i j * a j = w i from congrFun ha i)
  have sub : A ≤ S := inf_le_left
  have ker : A.comap S.subtype ≤ LinearMap.ker f := by
    intro x hx
    have rad := (mem_restrictedMatrixRadical Q S x.val).mp hx
    exact funext fun i ↦ rad.2 (u i) (Submodule.subset_span (mem i))
  have le := Submodule.finrank_mono ker
  rw [(Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at le
  have eq := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun] at eq
  change finrank k A + 3 ≤ finrank k S
  omega

/-- A top singular component of codimension one in its own span
defines a normal flag of transverse rank at least three. -/
theorem singularComponent_normalFlag [Infinite k] [NeZero (3:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (Z : Set (Vec k n)) (hZ : maxSingularComponent F Z) {d : ℕ}
    (dim : affineDim (singularCone F)=d) (codim : d+1=finrank k (Submodule.span k Z)) :
    ∃ (A H : Submodule k (Vec k n)) (R : ℕ),
      3 ≤ R ∧ normalFlag F A (Submodule.span k Z) H R := by
  let S := Submodule.span k Z
  obtain ⟨i,y,one,⟨x,hx,active⟩,grad,tangent,locus⟩ := singularSpan_gradientLine
    F hom Z hZ dim codim
  let q := pderiv i F
  let Q : Mat k n := (2 : k)⁻¹ • quadricHessian k n q
  have cubic : F.IsHomogeneous 3 := hom
  have quadric := quadricHessian_spec (show q.IsHomogeneous 2 from cubic.pderiv)
  have values (v : Vec k n) : quad Q v = eval v q := by
    change v ⬝ᵥ ((2 : k)⁻¹ • _) *ᵥ v = _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show v ⬝ᵥ _ *ᵥ v = _ from quadric.2.2 v,
      inv_mul_cancel_left₀ (NeZero.ne (2 : k))]
  have sym : Q.IsSymm := quadric.1.smul _
  let A := restrictedMatrixRadical Q S
  have lower := spanningQuadric_rank Z hZ.2.1 Q sym
    (fun z hz ↦ (values z).trans ((hZ.2.2.1 hz).2 i)) ⟨x,hx,(values x).trans_ne active⟩
  change finrank k A + 3 ≤ finrank k S at lower
  let g := dotProductEquiv k (Fin n) y
  have ny : y ≠ 0 := fun h ↦ zero_ne_one ((congrFun h i).symm.trans one)
  have ng : g ≠ 0 := (dotProductEquiv k _).map_ne_zero_iff.mpr ny
  refine ⟨A,g.ker,finrank k S-finrank k A,by omega,
    inf_le_left,fun v hv ↦ (tangent v hv).2,by simpa using g.finrank_ker_add_one_of_ne_zero ng,
    y,Q,ny,sym,rfl,fun v hv j ↦ ?_,Set.ext (mem_restrictedMatrixRadical Q S),
    Nat.add_sub_of_le (by omega : finrank k A ≤ finrank k S)⟩
  rw [values]
  exact grad v hv j

/-- The geometric rank and all tensors in the flag follow from the quadric
component alone, before proving descent of the hyperplane. -/
theorem quadricSpan_geometricFlag {K : Type} [Field K] [NeZero (2:Alg K)] [NeZero (3:Alg K)] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (codim : singularCodim F 3) (component : quadricSpan F) :
    ∃ (Z : Set (Vec (Alg K) n)) (A H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      maxSingularComponent (geometric F) Z ∧ finrank (Alg K) (Submodule.span (Alg K) Z)+3 = n ∧
      3 ≤ R ∧ normalFlag (geometric F) A (Submodule.span (Alg K) Z) H R := by
  obtain ⟨d,dim,ambient⟩ := codim
  obtain ⟨Z,hZ,span,_⟩ := component
  obtain ⟨A,H,R,rank,flag⟩ := singularComponent_normalFlag (hom.map _) Z hZ dim (by omega)
  exact ⟨Z,A,H,R,hZ,span,rank,flag⟩

end DimensionGrowth
