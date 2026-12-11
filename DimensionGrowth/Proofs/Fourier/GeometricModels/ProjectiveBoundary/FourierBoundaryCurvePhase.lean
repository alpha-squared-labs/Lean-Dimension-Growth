/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveComponents
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverRestriction
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-! On any affine integral curve, all the binary levels of the regular
Artin–Schreier sheaf have trivial compact cohomology above degree two.
The phase may be constant and its full cover may be disconnected. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fourierAffineReduced_compactConstantHigher {K A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [CommRing A] [IsReduced A] [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A≤1)
    {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of K)) [IsProper p] (over : j ≫ p=Spec.algebraMap K A) (a d : ℕ) :
    let R := ZMod (2^a)
    Subsingleton (compactCohomology j ((constantSheaf (Spec (.of A)).smallEtaleTopology
      (ModuleCat.{0} R)).obj (ModuleCat.of R R)) (d+3)) := by
  intro R
  let e := AlgEquiv.quotientBot K A
  let v : Spec (.of (A ⧸ (⊥ : Ideal A))) ⟶ Spec (.of A) := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op).hom
  have : IsIso v := inferInstanceAs (IsIso (Scheme.Spec.mapIso _).hom)
  have : Finite {x : Spec (.of A) // x ∉ Set.range v} := by
    have sur := (Scheme.homeoOfIso (asIso v)).surjective
    have : IsEmpty {x : Spec (.of A) // x ∉ Set.range v} := ⟨fun x ↦ x.property (sur x.val)⟩
    infer_instance
  let F := (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let H := extensionByZero (v ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (d+3)
  let ex := (compactCohomology_cofiniteInterior v j p F (d+1)).trans
    (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) v (ModuleCat.of R R))).addCommGroupIsoToAddEquiv
  have fac : (v ≫ j) ≫ p=Spec.algebraMap K (A ⧸ (⊥ : Ideal A)) := by
    rw [Category.assoc,over]
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact e.symm.commutes x
  have van := fourierReducedAffineCurve_compactHigher (K:=K) (⊥ : Ideal A) Ideal.isRadical_bot
    ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans_le dim) (v ≫ j) p fac a d
  exact ⟨fun x y ↦ ex.injective (van.elim _ _)⟩

/-- On the actual full cover of a phase on a curve, compact Shapiro gives
higher vanishing at every binary precision without a condition on the
generic polynomial or its splitting field. -/
theorem fourierAffinePhaseCurve_higher {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [NeZero (2:K)] [CommRing A] [IsDomain A] [Algebra k A] [Algebra K A] [Algebra.FiniteType K A]
    (r : A) (dim : ringKrullDim A≤1) {X Y : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of K)) [IsProper p] (over : j ≫ p=Spec.algebraMap K A)
    (i : Spec (.of (Cover k r)) ⟶ Y) [IsOpenImmersion i] (g : Y ⟶ X) [IsFinite g]
    (sq : IsPullback (Spec.algebraMap A (Cover k r)) i j g) (a d : ℕ) :
    Subsingleton (topTwistAdicLevel (k:=k) r j a (d+3)) := by
  let C := Cover k r
  have : Algebra.Etale A C := (finiteEtale_fibre k A r).1
  have : Module.Finite A C := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  have : Algebra.FiniteType K C := Algebra.FiniteType.trans (R:=K) (S:=A) (A:=C) inferInstance inferInstance
  have : IsReduced C := TauCeti.isReduced_of_smooth A C
  have fac : i ≫ g ≫ p=Spec.algebraMap K C := by
    rw [←Category.assoc,←sq.w,Category.assoc,over]
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    rfl
  have dc : ringKrullDim C≤ringKrullDim A := Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap A C)) (fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h)
  have van := fourierAffineReduced_compactConstantHigher (dc.trans dim) i (g ≫ p) fac a d
  let e := fourierPhase_compactShapiro r j i g sq a (d+3)
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

/-- A compactification for these actual phase groups is already provided
by the graph compactification of the polynomial over the original curve. -/
theorem fourierAffinePhaseCurve_modelHigher {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [NeZero (2:K)] [CommRing A] [IsDomain A] [Algebra k A] [Algebra K A] [Algebra.FiniteType K A]
    (r : A) (dim : ringKrullDim A≤1) (M : FourierAmbientCoverModel (k:=k) (K:=K) r) (a d : ℕ) :
    Subsingleton (topTwistAdicLevel (k:=k) r M.base.j a (d+3)) :=
  fourierAffinePhaseCurve_higher r dim M.base.j M.base.p M.base.obj.ι_π M.openCover M.finiteMap M.square a d

end DimensionGrowth
