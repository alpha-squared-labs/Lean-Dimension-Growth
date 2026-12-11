/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksBoundaryRestriction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineWeights

/-! On an affine open-complement pair, the closed term of the canonical
localization sequence has the integral weights of its own signed affine
tower. The comparison uses the same Frobenius operator at each precision. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "sp" => stacksCharacterLimit ι ψ

def hasWeightsAt {V : ℕᵒᵖ ⥤ ModuleCat.{1} (Integral k)} (F : V ⟶ V) (Q : ℝ) (i : ℤ) : Prop :=
  ∃ _ : Module.Finite Coeff ((sp).obj V), ∀ α ∈ (((sp).map F).hom.charpoly.map ι).roots,
    ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2)

theorem hasWeightsAt_of_iso {V W : ℕᵒᵖ ⥤ ModuleCat.{1} (Integral k)} (a : V ⟶ V) (b : W ⟶ W) (e : V ≅ W)
    (comm : a ≫ e.hom = e.hom ≫ b) (Q : ℝ) (i : ℤ) (wt : hasWeightsAt ι ψ b Q i) : hasWeightsAt ι ψ a Q i := by
  obtain ⟨fin,wt⟩ := wt
  have small : Module.Finite Coeff ((sp).obj V) := Module.Finite.equiv ((sp).mapIso e).symm.toLinearEquiv
  exact ⟨small,(stacksTowerRoots_congr ι ψ a b e comm).symm ▸ wt⟩

variable {F A : Type} [Field F] [Fintype F] [CommRing A] [Nontrivial A] [Algebra F A] [Algebra.FiniteType F A]
  [Algebra k A] (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2)
  (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q) (hp : 2 ≠ p)
local notation "closureF" => Alg F
local notation "lift" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "D" => signedTower (k:=k) r s (KummerSign.cover_finiteEtale s unit two).1
local notation "φ" f:arg J:arg i:arg => compactSupportSheafFrobenius (Λ) f J (closureF) p q card i

include odd hp in
theorem affineSignedChart_weights (f : Spec (.of A) ⟶ Spec (.of F)) (eq : f = Spec.algebraMap F A)
    (J : CompactificationOf (Over.mk f)) (i : ℤ) :
    hasWeightsAt ι ψ (Functor.whiskerLeft ((D) ⋙ (lift (Spec (.of A)))) (φ f J i)) (Fintype.card F) i := by
  subst f
  obtain ⟨fin,h⟩ := affineSignedStacksFrobenius_weights ι ψ r s unit two odd J i p q card hp
  refine ⟨fin,?_⟩
  intro x hx
  obtain ⟨w,le,_,hw⟩ := h x (Polynomial.isRoot_of_mem_roots hx)
  exact ⟨w,le,hw⟩

variable {Ω' : Type} [Field Ω'] [Algebra F Ω'] {X Z : Scheme.{0}} (g : X ⟶ Spec (.of F)) [QuasiCompact g]
    (J : CompactificationOf (Over.mk g)) (O : X.Opens) (z : Z ⟶ X) [IsClosedImmersion z]
    (comp : Set.range O.ι.base = (Set.range z.base)ᶜ) (T : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
    (T' : ℕᵒᵖ ⥤ ModSheaf Z (Integral k)) (c : T ⋙ arithmeticPullback z (ModuleCat.{0} (Integral k)) ≅ T')
local notation "H" i:arg => compactSupportSheafCohomology (Λ) g J Ω' i
local notation "Hz" i:arg => compactSupportSheafCohomology (Λ) (z ≫ g) (J.restrictClosed z) Ω' i
local notation "Fr" f:arg J:arg i:arg => compactSupportSheafFrobenius (Λ) f J Ω' p q card i
local notation "P" => (T ⋙ (lift X)) ⋙ etaleModuleClosedPart (Λ) z
local notation "P₁" => T ⋙ constructibleBoundaryFunctor (R:=Λ) O ⋙ (lift X)
local notation "P₂" => T ⋙ arithmeticPullback z (ModuleCat.{0} (Λ)) ⋙ (lift Z)
local notation "B" => T' ⋙ (lift Z)

def closedAffineTowerComparison (i : ℤ) : (P) ⋙ (H i) ≅ (B) ⋙ (Hz i) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (smallBoundaryLift (Λ) O z comp).symm) (H i) ≪≫
    stacksBoundaryRestriction (Ω:=Ω') g J O z comp T i ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight c (lift Z)) (Hz i)

theorem closedAffineTowerComparison_frobenius (i : ℤ) :
    Functor.whiskerLeft (P) (Fr g J i) ≫ (closedAffineTowerComparison (Ω' := Ω') g J O z comp T T' c i).hom =
      (closedAffineTowerComparison (Ω' := Ω') g J O z comp T T' c i).hom ≫ Functor.whiskerLeft (B) (Fr (z ≫ g) (J.restrictClosed z) i) := by
  let a := Functor.isoWhiskerLeft T (smallBoundaryLift (Λ) O z comp).symm
  let b := stacksBoundaryRestriction (Ω:=Ω') g J O z comp T i
  let d := Functor.isoWhiskerRight c (lift Z)
  have u := stacksBoundaryRestriction_frobenius (Ω:=Ω') g J O z comp T i p q card
  apply NatTrans.ext
  funext n
  have v := congrArg (fun s ↦ NatTrans.app s n) u
  change (Fr g J i).app ((P₁).obj n) ≫ b.hom.app n = b.hom.app n ≫ (Fr (z ≫ g) (J.restrictClosed z) i).app ((P₂).obj n) at v
  change (Fr g J i).app _ ≫ ((H i).map (a.hom.app n) ≫ b.hom.app n ≫ (Hz i).map (d.hom.app n)) =
    ((H i).map (a.hom.app n) ≫ b.hom.app n ≫ (Hz i).map (d.hom.app n)) ≫ (Fr (z ≫ g) (J.restrictClosed z) i).app _
  rw [← Category.assoc,← (Fr g J i).naturality,Category.assoc,← Category.assoc _ (b.hom.app n) _,v,Category.assoc,
    ← (Fr (z ≫ g) (J.restrictClosed z) i).naturality,Category.assoc,Category.assoc]

end DimensionGrowth.Deligne
