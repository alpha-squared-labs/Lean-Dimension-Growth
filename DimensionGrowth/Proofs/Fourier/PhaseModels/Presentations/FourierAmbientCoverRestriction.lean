/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTopDegreeComparison

/-! A compactified full additive cover of the ambient phase restricts to the
actual additive covers on all open phase charts, with the same finite map
of proper schemes. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] (r : A)

/-- A finite morphism extending the full regular phase cover of the ambient
affine scheme. No irreducibility is required of that ambient scheme. -/
structure FourierAmbientCoverModel {K : Type} [Field K] [Algebra K A] (r : A) where
  base : TauCeti.Compactification (Spec.algebraMap K A)
  total : Scheme.{0}
  openCover : Spec (.of (Cover k r)) ⟶ total
  finiteMap : total ⟶ base.Xbar
  [openImmersion : IsOpenImmersion openCover]
  [finite : IsFinite finiteMap]
  square : IsPullback (Spec.algebraMap A (Cover k r)) openCover base.j finiteMap

attribute [instance] FourierAmbientCoverModel.openImmersion FourierAmbientCoverModel.finite
variable {K : Type} [Field K] [Algebra K A]

/-- The compactified phase on the base of an ambient cover model. Its
restriction to the affine interior is the original polynomial function. -/
def FourierAmbientCoverModel.HasPhaseProjection [IsAlgClosed K] [NeZero (2:K)]
    (M : FourierAmbientCoverModel (k:=k) (K:=K) r) : Prop :=
  ∃ b : M.base.Xbar ⟶ (parameterCompactification K 1).Xbar, IsProper b ∧
    M.base.j ≫ b = fourierPhaseParameter (K:=K) r ≫ (parameterCompactification K 1).j ∧
      b ≫ (parameterCompactification K 1).p = M.base.p

private theorem exists_ambientPhaseProjection [IsAlgClosed K] [NeZero (2:K)] [Algebra k K]
    [Algebra.FiniteType K A] : ∃ M : FourierAmbientCoverModel (k:=k) (K:=K) r, M.HasPhaseProjection r := by
  obtain ⟨M,W,i,g,oi,fg,sq,pr⟩ := fourierPhase_finiteCoverCompactificationOverLine (k:=k) (K:=K) r
  exact ⟨{base := M,total := W,openCover := i,finiteMap := g,openImmersion := oi,finite := fg,square := sq},pr⟩

/-- One compactification obtained from the graph of the ambient polynomial
phase. It is chosen before restricting to any of the components. -/
@[no_expose] def fourierAmbientCoverModel [IsAlgClosed K] [NeZero (2 : K)] [Algebra k K]
    [Algebra.FiniteType K A] : FourierAmbientCoverModel (k := k) (K := K) r :=
  (exists_ambientPhaseProjection (k:=k) (K:=K) r).choose

/-- The model that defines the geometric rank carries the original phase
projection to the complete parameter line. -/
theorem fourierAmbientCoverModel_hasPhaseProjection [IsAlgClosed K] [NeZero (2:K)] [Algebra k K]
    [Algebra.FiniteType K A] : (fourierAmbientCoverModel (k:=k) (K:=K) r).HasPhaseProjection r :=
  (exists_ambientPhaseProjection (k:=k) (K:=K) r).choose_spec

variable (M : FourierAmbientCoverModel (k := k) (K := K) r)
  {B : Type} [CommRing B] (φ : A →+* B) (s : B) (hs : φ r = s)
local notation "v" => Spec.map (CommRingCat.ofHom φ)
local notation "h" => Spec.algebraMap B (Cover k s)
include hs

omit [Field k] in
/-- The inverse image of each open affine phase chart under the same global
finite map is its specified Artin–Schreier cover, with the original phase. -/
theorem FourierAmbientCoverModel.restrict [IsOpenImmersion (v)] :
    ∃ i : Spec (.of (Cover k s)) ⟶ M.total, IsOpenImmersion i ∧ IsPullback (h) i ((v) ≫ M.base.j) M.finiteMap := by
  let := φ.toAlgebra
  let sq := AffineEtaleStalk.etaleChartBasePullback (coverBaseChart (k := k) r s hs)
  let a := Spec.map (CommRingCat.ofHom (EllipticHalving.baseChartRingMap (coverBaseChart (k := k) r s hs)))
  have : IsOpenImmersion a := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  exact ⟨a ≫ M.openCover,inferInstance,(sq.paste_horiz M.square.flip).flip⟩

variable [IsDomain B] [Algebra k B]

/-- Compact Shapiro in every degree and precision on the common ambient
compactification and the common compactified finite cover. -/
theorem FourierAmbientCoverModel.compactShapiro [IsOpenImmersion (v)] :
    ∃ i : Spec (.of (Cover k s)) ⟶ M.total, ∃ _oi : IsOpenImmersion i,
      IsPullback (h) i ((v) ≫ M.base.j) M.finiteMap ∧ ∀ n d,
        Nonempty (topTwistAdicLevel (k := k) s ((v) ≫ M.base.j) n d ≃+
          compactCohomology i (fourierCoverUnit k s (ZMod (2^n))) d) := by
  obtain ⟨i,oi,sq⟩ := M.restrict r φ s hs
  exact ⟨i,oi,sq,fun n d ↦ ⟨fourierPhase_compactShapiro s ((v) ≫ M.base.j) i M.finiteMap sq n d⟩⟩

/-- The cyclic smooth top group kills the nontrivial specialization on that
same compactification at every integral smooth chart of the ambient phase. -/
theorem FourierAmbientCoverModel.topDegree [IsOpenImmersion (v)] [IsDomain (Cover k s)] [NoetherianSpace (Spec (.of (Cover k s)))] (e : ℕ)
    [SmoothOfRelativeDimension e ((h) ≫ (v) ≫ Spec.algebraMap K A)]
    (odd : ringChar k ≠ 2) (degree : FourierStacksTopDegree K e) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) s ((v) ≫ M.base.j) (2*e)))) := by
  obtain ⟨i,oi,sq,shapiro⟩ := M.compactShapiro r φ s hs
  let p := (h) ≫ (v) ≫ Spec.algebraMap K A
  let T := TauCeti.Compactification.ofHom i (M.finiteMap ≫ M.base.p) (f := p) (by
    rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc,M.base.obj.ι_π])
  apply fourierAdic_specialize_of_cyclic s ((v) ≫ M.base.j) (2*e) _ odd ι ψ nt
  intro n
  exact ⟨(shapiro n (2*e)).some.trans ((fourierStacksConstantCompactEquiv i (ZMod (2^n)) (2*e)).trans
    (degree _ p T n).some)⟩

end DimensionGrowth
