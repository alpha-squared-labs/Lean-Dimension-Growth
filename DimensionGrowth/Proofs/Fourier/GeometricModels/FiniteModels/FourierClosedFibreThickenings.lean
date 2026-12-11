/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneProperClosedFibre
public import Mathlib.RingTheory.KrullDimension.Zero
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperComplete

/-! Infinitesimal stages of the finite étale lifting problem in Stacks 0A48. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- A finite étale cover of the zeroth adic fibre extends to a compatible
tower of finite étale covers, with cartesian transition squares at every
order. The base ring and the morphism to it are arbitrary. -/
theorem fourierFiniteEtale_formalLiftTower (R : Type) [CommRing R] (I : Ideal R)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) (U : FiniteEtaleOver (adicBaseChange R I p 0)) :
    ∃ V : ∀ n, FiniteEtaleOver (adicBaseChange R I p n), V 0 = U ∧
      ∀ n, ∃ t : (V n).left ⟶ (V (n+1)).left,
        IsPullback t (V n).hom (V (n+1)).hom (adicBaseChangeSucc R I p n) := by
  have lift (n : ℕ) (W : FiniteEtaleOver (adicBaseChange R I p n)) :
      ∃ W' : FiniteEtaleOver (adicBaseChange R I p (n+1)), ∃ t : W.left ⟶ W'.left,
        IsPullback t W.hom W'.hom (adicBaseChangeSucc R I p n) := by
    let E : (adicBaseChange R I p n).Etale := MorphismProperty.Over.mk ⊤ W.hom W.prop.2
    obtain ⟨E',t,cart⟩ := exists_etale_isPullback_adicBaseChangeSucc R I p n E
    have fin : IsFinite E'.hom := (Stacks.Thickenings.isFinite_iff_of_isFiniteOrderThickening
      _ _ _ _ (isFiniteOrderThickening_adicBaseChangeSucc R I p n) cart).mp W.prop.1
    exact ⟨MorphismProperty.Over.mk ⊤ E'.hom ⟨fin,E'.prop⟩, t, cart⟩
  choose next ht using lift
  let V : ∀ n, FiniteEtaleOver (adicBaseChange R I p n) := fun n ↦
    Nat.rec (motive := fun n ↦ FiniteEtaleOver (adicBaseChange R I p n)) U next n
  exact ⟨V,rfl, fun n ↦ ht n (V n)⟩

/-- An étale cohomological bound on the zeroth adic fibre passes to
every stage of the tower along the nilpotent closed immersions. -/
theorem FourierAnnihilatorBound.adicStages (R : Type) [CommRing R] (I : Ideal R)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) {m d : ℕ}
    (first : FourierAnnihilatorBound (adicBaseChange R I p 0) m d) (n : ℕ) :
    FourierAnnihilatorBound (adicBaseChange R I p n) m d := by
  induction n with
  | zero => exact first
  | succ n ih =>
    let j := adicBaseChangeSucc R I p n
    have thick := (isFiniteOrderThickening_adicBaseChangeSucc R I p n).isThickening
    have : IsClosedImmersion j := thick.1
    have : UniversalHomeomorphism j := (universalHomeomorphism_iff_integral_universallyInjective_surjective j).mpr
      ⟨inferInstance, inferInstance, ⟨thick.2⟩⟩
    exact ih.of_universalHomeomorphism j

/-- Over a zero-dimensional local ring the closed fibre of any scheme
is universally homeomorphic to that scheme. -/
theorem fourierClosedFibre_zeroDimensional_base (R : Type) [CommRing R] [IsLocalRing R]
    [Ring.KrullDimLE 0 R] {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) :
    UniversalHomeomorphism (closedFibreInclusion R p) := by
  have : IsClosedImmersion (residueFieldPoint R) := isClosedImmersion_residueFieldPoint R
  have h : UniversalHomeomorphism (residueFieldPoint R) := by
    rw [universalHomeomorphism_iff_integral_universallyInjective_surjective]
    refine ⟨inferInstance, inferInstance, ⟨?_⟩⟩
    have : Subsingleton (Spec (.of R)) := inferInstanceAs (Subsingleton (PrimeSpectrum R))
    intro x
    exact ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField R), Subsingleton.elim _ _⟩
  exact ⟨MorphismProperty.pullback_fst p (residueFieldPoint R) h.universally_isHomeomorph⟩

/-- The finite projective-line models satisfy the binary-power bound on
the whole scheme over any zero-dimensional local parameter base with
separably closed residue field, including every Artinian such base. -/
theorem fourierFiniteProperModel_zeroDimensionalBase_bound (k : Type) [Field k] [NeZero (2 : k)]
    {V : Scheme.{0}} (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
    (R : Type) [CommRing R] [IsLocalRing R] [Ring.KrullDimLE 0 R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k))) (a : ℕ) :
    FourierAnnihilatorBound (pullback b (t ≫ (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))))) (2^a) 2 := by
  let p := pullback.fst b (t ≫ (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))))
  have := fourierClosedFibre_zeroDimensional_base R p
  exact (fourierFiniteProperModel_closedFibreBound k t R b a).of_universalHomeomorphism (closedFibreInclusion R p)

/-- On every infinitesimal neighbourhood of the closed fibre of a finite
plane model, every abelian sheaf killed by a fixed power of two has zero
cohomology above degree two. -/
theorem fourierFiniteProperModel_adicBound (k : Type) [Field k] [NeZero (2 : k)]
    {V : Scheme.{0}} (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
    (R : Type) [CommRing R] [IsLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k))) (a n : ℕ) :
    FourierAnnihilatorBound (adicBaseChange R (IsLocalRing.maximalIdeal R)
      (pullback.fst b (t ≫ (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))))) n) (2^a) 2 := by
  let p := pullback.fst b (t ≫ (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))))
  apply FourierAnnihilatorBound.adicStages R (IsLocalRing.maximalIdeal R) p
  have first (J : Ideal R) (eq : J = IsLocalRing.maximalIdeal R) :
      FourierAnnihilatorBound (pullback p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) (2^a) 2 := by
    subst J
    exact fourierFiniteProperModel_closedFibreBound k t R b a
  exact first _ (pow_one _)

end DimensionGrowth
