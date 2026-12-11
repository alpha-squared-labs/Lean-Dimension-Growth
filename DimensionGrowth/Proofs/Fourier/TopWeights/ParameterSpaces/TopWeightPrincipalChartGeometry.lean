/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedPrincipalChart
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FieldDescent
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic

/-! Descent of smoothness of a specified relative dimension and geometric
connectedness for the finite-field models of principal parameter strata. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 650000

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {X Y : Scheme.{0}} (f : X ⟶ Spec (.of K)) (h : Y ⟶ Spec (.of Ω)) (v : Y ⟶ X)
    (sq : IsPullback v h f (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))

include sq in
/-- The relative dimension on the geometric chart descends point by
point, including when the finite-field chart has no rational points. -/
theorem smoothDimension_of_chartBaseChange (d : ℕ) (sm : SmoothOfRelativeDimension d h) :
    SmoothOfRelativeDimension d f := by
  obtain ⟨surj,flat,qc⟩ := Stacks.QuasiProjectiveFieldDescent.faithfullyFlat_extensionMap K Ω
  have : Smooth f := MorphismProperty.of_isPullback_of_descendsAlong (P:=@Smooth)
    (Q:=@Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip ⟨⟨surj,flat⟩,qc⟩ (SmoothOfRelativeDimension.smooth d h)
  have onto : Surjective v := MorphismProperty.of_isPullback sq.flip surj
  apply Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f d
  intro x
  obtain ⟨y,rfl⟩ := onto.1 x
  exact (topologicalKrullDimAt_fiber_eq_of_isPullback sq y).symm.trans
    (fiberDimensionAt_eq_of_smoothOfRelativeDimension h d y)

include sq in
/-- A connected chart over the chosen algebraic closure also gives
connectedness over the ground field and over Lean's canonical closure. -/
theorem connected_of_chartBaseChange [IsAlgClosure K Ω] [ConnectedSpace Y] :
    ConnectedSpace X ∧ ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K))))) := by
  have surj := (Stacks.QuasiProjectiveFieldDescent.faithfullyFlat_extensionMap K Ω).1
  have onto : Surjective v := MorphismProperty.of_isPullback sq.flip surj
  let e := IsAlgClosure.equiv K (Alg K) Ω
  let iso := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let b := Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))
  have equal : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = iso.hom ≫ b := by
    change Spec.map _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun c ↦ (e.commutes c).symm)))
  have pb : IsPullback v (h ≫ iso.hom) f b :=
    sq.of_iso (Iso.refl _) (Iso.refl _) iso (Iso.refl _) (by simp) (by simp) (by simp) (by simpa using equal)
  exact ⟨onto.1.connectedSpace v.continuous,(Scheme.homeoOfIso pb.isoPullback).connectedSpace_iff.mp inferInstance⟩

variable {k : Type} [Field k] [Finite k] {p : ℕ}
local notation "Ω₀" => Alg k
local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- A marked geometric smooth connected stratum admits an arithmetic
principal presentation with all three geometric hypotheses of the curve
trace formula and a rational point at the prescribed coordinates. -/
theorem smoothPointedPrincipalParameter_descent (J : Ideal (Poly Ω₀ p)) (h : Poly Ω₀ p)
    (d : ℕ) [ConnectedSpace (Spec (.of (loc J h)))] (sm : SmoothOfRelativeDimension d (Spec.algebraMap Ω₀ (loc J h)))
    (z : Vec Ω₀ p) (on : z ∈ zeroLocus Ω₀ J) (nz : eval z h ≠ 0) :
    ∃ K : IntermediateField k Ω₀, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p),
        let f := Spec.algebraMap K (loc I g)
        principalParameterLocus (k:=k) I g = {x ∈ zeroLocus Ω₀ J | eval x h ≠ 0} ∧
        SmoothOfRelativeDimension d f ∧ ConnectedSpace (Spec (.of (loc I g))) ∧
        ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K))))) ∧
        ∃ a : (loc I g) →ₐ[K] K, extendVec (algebraMap K Ω₀) (principalPolynomialPointsEquiv I g a).val = z := by
  classical
  let := Fintype.ofFinite k
  obtain ⟨K,fin,finite,I,g,idealEq,cut,a,coords⟩ := pointedPrincipalParameter_descent J h z on nz
  subst h
  let e := polynomialPrincipalChartEquiv I J idealEq g
  have : IsAlgClosure K Ω₀ := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) K⟩
  let pb := AffineEtaleStalk.etaleChartBasePullback e
  obtain ⟨c₁,c₂⟩ := connected_of_chartBaseChange _ _ _ pb
  exact ⟨K,fin,finite,I,g,principalParameterLocus_of_baseChange I g J _ idealEq rfl,
    smoothDimension_of_chartBaseChange _ _ _ pb d sm,c₁,c₂,a,coords⟩

end DimensionGrowth.Deligne
