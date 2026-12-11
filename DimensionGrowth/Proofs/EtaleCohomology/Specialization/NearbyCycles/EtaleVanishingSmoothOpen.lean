/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingEtaleChart
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyTraitMember
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Smooth local acyclicity on an open of the original family, after an
arbitrary strictly henselian local change of parameter. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The restriction of a finitely presented morphism to its smooth locus is smooth. -/
theorem smooth_on_smoothLocus {Y S : Scheme.{0}} (π : Y ⟶ S) [LocallyOfFinitePresentation π] :
    Smooth (π.smoothLocus.ι ≫ π) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
  exact fun y _ ↦ y.property

variable {A : Type} [CommRing A] [StrictlyHenselianLocalRing A]
  {X U Z Y S : Scheme.{0}} {π : Y ⟶ S} {c : Spec (.of A) ⟶ S}
  {u : X ⟶ Y} {f : X ⟶ Spec (.of A)} (total : IsPullback u f π c)
  (η : GeometricPoint (Spec (.of A))) {v : U ⟶ η.source} {j : U ⟶ X}
  [QuasiCompact j] [QuasiSeparated j] (sq : IsPullback v j η.hom f) (i : Z ⟶ X)
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Z) (n : ℕ) [NeZero n]
local notation "C" => (constantSheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod n))).obj (ModuleCat.of (ZMod n) (ZMod n))

include total sq in
/-- Vanishing on a universally locally acyclic open for a finite cyclic module. -/
theorem traitMember_vanishingStalk_zero_of_open_of_cyclic {R : Type} [CommRing R] (N : ModuleCat.{0} R) [Finite N] (e : N ≃+ ZMod n) (O : Y.Opens)
    (acyclic : IsUniversallyLocallyAcyclic (O.ι ≫ π))
    (inside : ((s ≫ i) ≫ u) default ∈ O)
    (closed : ((s ≫ i) ≫ f) default = closedPoint A)
    (prime : ringChar K = 0 ∨ n.Coprime (ringChar K)) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((vanishing j i ((constantSheaf _ (ModuleCat.{0} R)).obj N)).homology q)) := by
  let g := O.ι ≫ π
  let g' := pullback.snd g c
  let a := pullback.fst g c
  let outer := IsPullback.of_hasPullback g c
  let k := total.lift (a ≫ O.ι) g' (by rw [Category.assoc,outer.w])
  have chart : IsPullback a k O.ι u := IsPullback.of_bot' outer total
  have : IsOpenImmersion k := MorphismProperty.of_isPullback (P := @IsOpenImmersion) chart inferInstance
  have base : k ≫ f = g' := total.lift_snd .. 
  have mem : ((s ≫ i) ≫ u) default ∈ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  let l := liftPointToOpen O.ι ((s ≫ i) ≫ u) mem
  let s' := chart.lift l (s ≫ i) (liftPointToOpen_fac ..)
  have fac : s' ≫ k = s ≫ i := chart.lift_snd .. 
  let cart := IsPullback.of_hasPullback k j
  let j' := pullback.fst k j
  let v' := pullback.snd k j ≫ v
  have generic : IsPullback v' j' η.hom g' := base ▸ cart.flip.paste_horiz sq
  obtain ⟨B,hX,hT⟩ := exists_bigEtaleSite_contains_pullback g c
  let z := (algebraicallyClosedPoint s').map (𝟙 _)
  have hclosed : (z.map g').LiesOver (closedPoint A) := by
    have w : s' ≫ g' = (s ≫ i) ≫ f := by rw [← base,← Category.assoc,fac]
    change (((Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ s') ≫ 𝟙 _) ≫ g') default = _
    simpa only [Category.comp_id,Category.assoc,w,Scheme.Hom.comp_apply,Subsingleton.elim
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) default) default] using closed
  have hchar : ringChar z.residueField = 0 ∨ n.Coprime (ringChar z.residueField) := by
    change ringChar (AlgebraicClosure K) = 0 ∨ n.Coprime (ringChar (AlgebraicClosure K))
    rwa [← Algebra.ringChar_eq K (AlgebraicClosure K)]
  exact vanishingStalk_zero_of_etaleChart i cart (𝟙 _) s s' (by simpa only [Category.comp_id] using fac.symm)
    N
    (traitMember_vanishingStalk_zero_of_cyclic B hX hT g' (𝟙 _) η v' j' generic s' n N e hclosed
      (acyclic _ c B hX hT z n (NeZero.pos n) hchar)) q

include total sq in
/-- A universally locally acyclic open in the original family controls the
actual finite-coefficient stalk after passage to the specified local base.
The coefficient modulus is invertible at the geometric point. -/
theorem traitMember_vanishingStalk_zero_of_open (O : Y.Opens)
    (acyclic : IsUniversallyLocallyAcyclic (O.ι ≫ π))
    (inside : ((s ≫ i) ≫ u) default ∈ O)
    (closed : ((s ≫ i) ≫ f) default = closedPoint A)
    (prime : ringChar K = 0 ∨ n.Coprime (ringChar K)) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((vanishing j i (C)).homology q)) :=
  traitMember_vanishingStalk_zero_of_open_of_cyclic total η sq i s n (ModuleCat.of (ZMod n) (ZMod n)) (AddEquiv.refl _) O acyclic inside closed prime q

end DimensionGrowth.EtaleNearbyCycles
