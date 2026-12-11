/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLocallyClosedCompactDiagram

/-! Each iterated localization term computes the compact cohomology
diagram of the original coefficients restricted to that locally closed
test stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {Z V X : Scheme.{0}} {J : Type} [SmallCategory J] {R : Type} [CommRing R] {m : ℕ}
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} R)

private theorem patternStalkOff (W : Fin m → V.Opens) (v : Fin m → Bool)
    (L : ModSheaf V R ⥤ ModSheaf V R) (F : ModSheaf V R) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ V) (miss : ¬ ∀ i, p default ∈ W i ↔ v i = true) :
    IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj ((patternCut W v L).obj F)) := by
  classical
  let w (i : Fin m) := decide (p default ∈ W i)
  have dec (i : Fin m) (y : Spec (.of Ω)) : p y ∈ W i ↔ w i = true := by
    rw [Subsingleton.elim y default]
    simp [w]
  have diff : v ≠ w := fun h ↦ miss (h ▸ fun i ↦ dec i default)
  have z := (patternCut_pullback W v w L p dec).2 diff F
  let H := (patternCut W v L).obj F
  let e := (arithmeticPullbackStalk p (ModuleCat.{0} R) (𝟙 _)).app H
  have zero := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map_isZero z).of_iso e.symm
  simpa only [Category.id_comp] using zero

/-- A locally closed immersion with the prescribed image computes the
entire leaf on its own compactification. The isomorphism is natural
through all maps of the original coefficient diagram. -/
def patternStratumCompact (j : V ⟶ X) [IsOpenImmersion j] (s : Z ⟶ V)
    [IsImmersion s] [QuasiCompact (s ≫ j)] (W : Fin m → V.Opens) (v : Fin m → Bool)
    (image : ∀ x : V, x ∈ Set.range s ↔ ∀ i, x ∈ W i ↔ v i = true)
    (D : J ⥤ ModSheaf V R) (L : ModSheaf V R ⥤ ModSheaf V R) (d : ℕ) :
    (D ⋙ patternCut W v L) ⋙ fourierCompactModuleFunctor j R d ≅
      ((D ⋙ L) ⋙ pb s) ⋙ fourierCompactModuleFunctor (s ≫ j).toImage R d := by
  let G := D ⋙ patternCut W v L
  let h := s ≫ j
  let A := extensionByZero j R
  have off (a : J) (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X) (hx : p default ∉ Set.range h) :
      IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj ((G ⋙ A).obj a)) := by
    by_cases hj : p default ∈ Set.range j
    · let t := liftPointToOpen j p hj
      have eq : t ≫ j = p := liftPointToOpen_fac j p hj
      have miss : ¬∀ i, t default ∈ W i ↔ v i = true := by
        intro ok
        obtain ⟨z,hz⟩ := (image _).2 ok
        exact hx ⟨z,(congrArg j hz).trans (congrArg (fun g : Spec (.of Ω) ⟶ X ↦ g default) eq)⟩
      rw [← eq]
      exact (patternStalkOff W v L (D.obj a) t miss).of_iso ((extensionByZero_interiorStalk j t).app (G.obj a))
    · exact extensionByZero_geometricBoundary j (G.obj a) p hj
  let u := (extensionByZeroAdjunction (R := R) j).unit
  have : ∀ F, IsIso (u.app F) := localizationUnitIso j
  have := NatIso.isIso_of_isIso_app u
  let back : A ⋙ pb j ≅ 𝟭 _ := Functor.isoWhiskerLeft A (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) j) ≪≫
    (asIso u).symm
  let res : (G ⋙ A) ⋙ pb h ≅ G ⋙ pb s :=
    Functor.isoWhiskerLeft (G ⋙ A) (arithmeticPullbackComp (ModuleCat.{0} R) s j) ≪≫
    Functor.isoWhiskerLeft G (Functor.isoWhiskerRight back (pb s))
  let cut := ((patternCut_pullback W v v L s (fun i z ↦ (image _).1 (Set.mem_range_self z) i)).1 rfl).some
  exact supportedImmersionCohomology h (G ⋙ A) off d ≪≫
    Functor.isoWhiskerRight (res ≪≫ Functor.isoWhiskerLeft D cut) (fourierCompactModuleFunctor h.toImage R d)

end DimensionGrowth.BettiPhaseGraph
