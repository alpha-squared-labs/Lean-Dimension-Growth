/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternStratumCompact
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutStalks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalSupportCut
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification

/-! Compact cohomology of selected sheaves on a closed subscheme containing
their support, with the actual induced compactification and all diagram maps. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V Z Y : Scheme.{0}} {J : Type} [SmallCategory J] {R : Type} [CommRing R]
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} R)

/-- Every transition in the compact diagram agrees with its closed
restriction; the closed compactification is the schematic image in the
given compactification. -/
def selectedClosedCompactIso (c : Z ⟶ V) [IsClosedImmersion c] (T : OpenClosedCut V)
    (support : T.support ⊆ Set.range c.base) (D : J ⥤ ModSheaf V R)
    (f : V ⟶ Y) [QuasiCompact f] (K : CompactificationOf (Over.mk f)) (d : ℕ) :
    (D ⋙ T.selector R) ⋙ fourierCompactModuleFunctor K.immersion R d ≅
      ((D ⋙ T.selector R) ⋙ pb c) ⋙ fourierCompactModuleFunctor (K.restrictClosed c).immersion R d := by
  let j := K.immersion
  let h := c ≫ j
  let G := D ⋙ T.selector R
  let E := extensionByZero j R
  have off (a : J) (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ K.space)
      (out : p default ∉ Set.range h) : IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj ((G ⋙ E).obj a)) := by
    by_cases hj : p default ∈ Set.range j
    · let t := liftPointToOpen j p hj
      have eq : t ≫ j = p := liftPointToOpen_fac j p hj
      have miss : t default ∉ T.support := by
        intro yes
        obtain ⟨z,hz⟩ := support yes
        exact out ⟨z,(congrArg j hz).trans (congrArg (fun m : Spec (.of Ω) ⟶ K.space ↦ m default) eq)⟩
      rw [← eq]
      exact (((T.selector_stalks R (D.obj a)) Ω t).2 miss).of_iso ((extensionByZero_interiorStalk j t).app (G.obj a))
    · exact extensionByZero_geometricBoundary j (G.obj a) p hj
  let u := (extensionByZeroAdjunction (R:=R) j).unit
  have : ∀ F, IsIso (u.app F) := localizationUnitIso j
  have := NatIso.isIso_of_isIso_app u
  let back : E ⋙ pb j ≅ 𝟭 _ := Functor.isoWhiskerLeft E (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) j) ≪≫
    (asIso u).symm
  let res : (G ⋙ E) ⋙ pb h ≅ G ⋙ pb c :=
    Functor.isoWhiskerLeft (G ⋙ E) (arithmeticPullbackComp (ModuleCat.{0} R) c j) ≪≫
      Functor.isoWhiskerLeft G (Functor.isoWhiskerRight back (pb c))
  exact supportedImmersionCohomology h (G ⋙ E) off d ≪≫
    Functor.isoWhiskerRight res (fourierCompactModuleFunctor h.toImage R d)

variable {F : Type} [Field F] {m : ℕ}
local notation "P₀" => Poly F m
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- After any cartesian change of ambient scheme, the actual canonical
support lies inside the closed subscheme cut out by the vanishing ideal. -/
theorem canonicalCut_support_closedBaseChange (S : Set (Vec F m)) (d : ℕ)
    (a : V ⟶ Spec (.of (P₀))) (b : Z ⟶ Spec (.of (fourierComponentRing S))) (c : Z ⟶ V)
    (square : IsPullback b c (sp (Ideal.Quotient.mk (vanishingIdeal F S))) a) :
    ((canonicalSupportCut F S d).pull a).support ⊆ Set.range c.base := by
  let I := vanishingIdeal F S
  have inClosure : (canonicalSupportCut F S d).support ⊆ Set.range (sp (Ideal.Quotient.mk I)).base := by
    intro x hx
    cases d with
    | zero => exact False.elim hx
    | succ e =>
      have inside : x ∉ supportExterior F S := by
        rintro h
        rcases hx with gone | deeper
        · exact gone.2
        · exact deeper.1 h
      change x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
      change ¬ ¬ (vanishingIdeal F S).comap (MvPolynomial.map (σ:=Fin m) (algebraMap F F)) ≤ x.asIdeal at inside
      rw [Algebra.algebraMap_self,show MvPolynomial.map (σ:=Fin m) (RingHom.id F) = RingHom.id _ from RingHom.ext MvPolynomial.map_id,Ideal.comap_id] at inside
      exact not_not.mp inside
  rw [OpenClosedCut.support_pull]
  intro x hx
  obtain ⟨z,eq⟩ := inClosure hx
  obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback square z x eq
  exact ⟨w,hw⟩

end DimensionGrowth.Fourier
