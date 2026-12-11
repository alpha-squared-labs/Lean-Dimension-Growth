/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Determinant recognition in coordinates based at an arbitrary point of the spanning singular
component. Nonzero partials of the quadric give inverse charts on the closure of the projected
component. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The chosen projection centre can be any nonzero vector of the
original singular component, including a general smooth point of it. -/
theorem innerProjection_atPoint [CharZero k] {F : Poly k (n+1)} {S : Set (Vec k (n+1))}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F = n+1)
    (component : maxSingularComponent F S) (span : Submodule.span k S = ⊤)
    {p : Vec k (n+1)} (hp : p ∈ S) (nz : p ≠ 0) :
    ∃ (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (Q G : Poly k n),
      E (Pi.single 0 1) = p ∧ linearPullback E.toLinearMap F = innerProjectionForm Q G ∧
      Q.IsHomogeneous 2 ∧ G.IsHomogeneous 3 ∧ 3 ≤ effective Q ∧ Irreducible Q ∧ IsRelPrime Q G ∧
      maxSingularComponent (innerProjectionForm Q G) (E ⁻¹' S) ∧ Submodule.span k (E ⁻¹' S) = ⊤ ∧
      affineDim (E ⁻¹' S) = affineDim S := by
  let e : Vec k (n+1) := Pi.single 0 1
  have ne : e ≠ 0 := by
    intro z
    have atZero := congrFun z 0
    simp [e] at atZero
  let f := (LinearEquiv.toSpanNonzeroSingleton k _ e ne).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton k _ p nz)
  obtain ⟨E,he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have centre : E e = p := by
    have h := he (LinearEquiv.toSpanNonzeroSingleton k _ e ne 1)
    simp only [f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
    simpa only [LinearEquiv.toSpanNonzeroSingleton_one] using h.symm
  let H := linearPullback E.toLinearMap F
  have cubic : H.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have irreducible : Irreducible H := by
    apply cubic_irreducible_of_linearSection E.symm.toLinearMap cubic
    have eq : linearPullback E.symm.toLinearMap H = F := MvPolynomial.funext fun x ↦ by
      simp [H,eval_linearPullback]
    exact eq ▸ irr
  have essential : effective H = n+1 :=
    (surjectiveQuotient_effective E.toLinearMap E.surjective (fun x ↦ eval_linearPullback _ x F)).trans full
  have comp := maxSingularComponent_pullback E.toLinearMap E.surjective F component
  have images : E.symm '' S = E ⁻¹' S := Set.ext fun x ↦
    ⟨fun ⟨y,hy,eq⟩ ↦ eq ▸ (show E (E.symm y) ∈ S by simpa), fun h ↦ ⟨E x,h,E.symm_apply_apply x⟩⟩
  have spanning : Submodule.span k (E ⁻¹' S) = ⊤ := by
    rw [←images, ←show Submodule.map E.symm.toLinearMap (Submodule.span k S) =
      Submodule.span k (E.symm '' S) from Submodule.map_span .., span, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr E.symm.surjective
  obtain ⟨Q,G,q,g,eq,r,qi,coprime⟩ := innerProjection_equations cubic irreducible essential
    comp.2.1 spanning comp.2.2.1 (show E e ∈ S from centre.symm ▸ hp)
  refine ⟨E,Q,G,centre,eq,q,g,r,qi,coprime,eq ▸ comp,spanning,?_⟩
  apply le_antisymm (linearImage_dimension_le S (E ⁻¹' S) E.toLinearMap E.symm.toLinearMap
    (fun _ hx ↦ hx) (fun x _ ↦ E.symm_apply_apply x))
  exact linearImage_dimension_le (E ⁻¹' S) S E.symm.toLinearMap E.toLinearMap
    (fun x hx ↦ by change E (E.symm x) ∈ S; simpa) (fun x _ ↦ E.apply_symm_apply x)

/-- Clearing the inverse denominator recovers a scalar multiple of
the original point. Consequently the rational inverse takes even
points of the image closure back into the actual component. -/
theorem innerProjection_closureInverse {Q G : Poly k n} {S : Set (Vec k (n+1))}
    (cone : closedCone S) (sing : S ⊆ singularCone (innerProjectionForm Q G))
    {x : Vec k n} (hx : x ∈ zeroLocus k (vanishingIdeal k (Fin.tail '' S)))
    (j : Fin n) (regular : gradientAt Q x j ≠ 0) :
    Fin.cons (-gradientAt G x j / gradientAt Q x j) x ∈ S := by
  let A := pderiv j Q
  let B := pderiv j G
  let coordinates : Fin (n+1) → Poly k n := Fin.cons (-B) (fun i ↦ A * X i)
  let lift := aeval (R := k) coordinates
  have values (y : Vec k n) (f : Poly k (n+1)) :
      eval y (lift f) = eval (Fin.cons (-eval y B) (eval y A • y)) f := by
    change aeval (R := k) y (aeval _ f) = aeval (R := k) (Fin.cons (-eval y B) (eval y A • y)) f
    rw [comp_aeval_apply]
    have eq : (fun i : Fin (n+1) ↦ aeval y (coordinates i)) =
        Fin.cons (-eval y B) (eval y A • y) := by
      funext i
      cases i using Fin.cases <;> simp [coordinates,aeval_eq_eval]
    rw [eq]
  have recover (z : Vec k (n+1)) (hz : z ∈ S) :
      Fin.cons (-eval (Fin.tail z) B) (eval (Fin.tail z) A • Fin.tail z) =
        eval (Fin.tail z) A • z := by
    have rel := ((innerProjectionForm_singular Q G (z 0) (Fin.tail z)).mp
      (by simpa only [Fin.cons_self_tail] using sing hz)).2.2 j
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Pi.smul_apply,smul_eq_mul]
      change z 0 * eval (Fin.tail z) A + eval (Fin.tail z) B = 0 at rel
      linear_combination -rel
    | succ i => simp [Fin.tail]
  have lifted : Fin.cons (-eval x B) (eval x A • x) ∈ S := by
    apply cone.1.le
    intro f hf
    apply (values x f).symm.trans
    exact hx (lift f) (fun _ ⟨z,hz,eq⟩ ↦ eq ▸
      ((values (Fin.tail z) f).trans (recover z hz ▸ hf _ (cone.2 _ z hz))))
  have rescale := cone.2 (eval x A)⁻¹ _ lifted
  convert rescale using 1
  funext i
  cases i using Fin.cases with
  | zero => simp [A,B,gradientAt,div_eq_inv_mul]
  | succ i =>
    have unit : eval x A ≠ 0 := regular
    simp [unit]

set_option maxHeartbeats 500000 in
/-- On the spanning component some nonzero partial chart is dense and
has singleton projection fibres. Thus the image and its closure have
the dimension of the original component. -/
theorem innerProjection_componentDimension [IsAlgClosed k] [CharZero k] {Q G : Poly k n}
    (quadric : Q.IsHomogeneous 2) (rank : 3 ≤ effective Q) {S : Set (Vec k (n+1))}
    (component : maxSingularComponent (innerProjectionForm Q G) S)
    (span : Submodule.span k S = ⊤) {d : ℕ} (dim : affineDim S = d) :
    affineDim (Fin.tail '' S) = d ∧ ∃ j : Fin n,
      vanishingIdeal k {x ∈ S | gradientAt Q (Fin.tail x) j ≠ 0} = vanishingIdeal k S := by
  classical
  let T := Fin.tail '' S
  let M := quadricHessian k n Q
  have grad (x : Vec k n) : gradientAt Q x = M *ᵥ x := by
    funext i
    rw [gradientAt, (quadricHessian_spec quadric).2.1]
    simp [linForm, M, Matrix.mulVec, dotProduct]
  obtain ⟨j,dj⟩ : ∃ j : Fin n, ∃ z ∈ S, gradientAt Q (Fin.tail z) j ≠ 0 := by
    by_contra! none
    have kernel : Submodule.span k T ≤ M.mulVecLin.ker := Submodule.span_le.mpr (by
      rintro _ ⟨z,hz,rfl⟩
      change M *ᵥ Fin.tail z = 0
      rw [←grad]
      exact _root_.funext fun i ↦ none i z hz)
    have all := (innerProjection_imageGeometry component.2.1 span).2
    have zero : M.mulVecLin.ker = ⊤ := top_unique (all ▸ kernel)
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [zero,finrank_top,finrank_fin_fun,finrank_range_mulVecLin,show M.rank = effective Q from
      quadricHessian_rank_effective quadric] at h
    omega
  let D : Poly k (n+1) := rename Fin.succ (pderiv j Q)
  let P := vanishingIdeal k S
  obtain ⟨s,hs⟩ := P.fg_of_isNoetherianRing
  let U : Chart k (n+1) := ⟨s.toList,[D]⟩
  have on (z : Vec k (n+1)) : z ∈ U.carrier ↔ z ∈ S ∧ gradientAt Q (Fin.tail z) j ≠ 0 := by
    have points : zeroLocus k (Ideal.span (s : Set (Poly k (n+1)))) = S := hs ▸ component.1.1
    rw [←points,zeroLocus_span]
    simp only [U,Chart.carrier,Set.mem_ofPred_eq,Finset.mem_toList,List.mem_singleton,
      forall_eq,Finset.mem_coe,aeval_eq_eval,D,eval_rename,gradientAt]
    rfl
  obtain ⟨z,hz,nz⟩ := dj
  have nd : D ∉ P := fun h ↦ nz ((eval_rename ..).symm.trans (h _ hz))
  have dense : vanishingIdeal k U.carrier = P := le_antisymm
    (vanishingIdeal_le_prime_of_open P component.2.1 D nd _ (fun x hx h ↦
      (on x).mpr ⟨component.1.1 ▸ hx, fun zero ↦ h ((eval_rename ..).trans zero)⟩))
    (vanishingIdeal_anti_mono (fun x hx ↦ ((on x).mp hx).1))
  obtain ⟨b,bd⟩ := U.exists_bound
  let f (i : Fin n) : Poly k (n+1) := X i.succ
  have fib (y : Vec k n) : dimAtMost {x | x ∈ U.carrier ∧ ∀ i, eval x (f i) = y i} 0 := by
    apply dimAtMost_zero_of_finite
    apply (Set.finite_singleton (Fin.cons (-gradientAt G y j / gradientAt Q y j) y)).subset
    rintro u ⟨hu,hy⟩
    have tail : Fin.tail u = y := _root_.funext fun i ↦ by
      change u i.succ = y i
      simpa only [f,eval_X] using hy i
    obtain ⟨inside,nonzero⟩ := (on u).mp hu
    have sing : Fin.cons (u 0) y ∈ singularCone (innerProjectionForm Q G) := by
      simpa only [←tail,Fin.cons_self_tail] using component.2.2.1 inside
    have head := ((innerProjection_inverseChart Q G y j (tail ▸ nonzero) (u 0)).mp sing).2
    change u = Fin.cons _ y
    rw [←head,←tail,Fin.cons_self_tail]
  have bound := constructible_fibre_dimension U.carrier ⟨_,Chart.complexity_carrier bd⟩ f fib
  have sub : (fun x i ↦ eval x (f i)) '' U.carrier ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,((on x).mp hx).1,?_⟩
    funext i
    change x i.succ = eval x (X i.succ)
    rw [eval_X]
  have same : affineDim U.carrier = affineDim S := congrArg (fun I : Ideal (Poly k (n+1)) ↦
    ringKrullDim (Poly k (n+1) ⧸ I)) dense
  have upper := coordinateImage_dimAtMost (dimAtMost_of_affineDim_le S dim.le) (Fin.succ : Fin n → Fin (n+1))
  have caps : affineDim T ≤ d := affineDim_le_of_dimAtMost upper
  refine ⟨caps.antisymm ?_,j,?_⟩
  · rw [Nat.cast_zero,add_zero] at bound
    exact (same.trans dim).symm.le.trans (bound.trans (affineDim_mono sub))
  · rw [show {x ∈ S | gradientAt Q (Fin.tail x) j ≠ 0} = U.carrier from Set.ext fun x ↦ (on x).symm]
    exact dense

end DimensionGrowth
