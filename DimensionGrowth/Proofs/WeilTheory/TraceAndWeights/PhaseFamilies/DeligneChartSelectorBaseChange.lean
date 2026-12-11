/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCutTree
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalChartSelector

/-! Descent of the whole bounded chart selector as a functor on integral
coefficient sheaves over the field of definition of its support. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped Classical ZeroObject
namespace DimensionGrowth.Deligne
open EtaleCompactSections FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem OpenClosedCut.pull_comp {X Y Z : Scheme.{0}} (T : OpenClosedCut Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (T.pull g).pull f = T.pull (f ≫ g) := by
  induction T with
  | retain | discard => rfl
  | branch O l r hl hr => simp only [pull,hl,hr]; rfl

def OpenClosedCut.selectorBaseChange {X Y : Scheme.{0}} (T : OpenClosedCut X) (f : Y ⟶ X) (R : Type) [CommRing R] :
    T.selector R ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅ arithmeticPullback f (ModuleCat.{0} R) ⋙ (T.pull f).selector R := by
  let P := arithmeticPullback f (ModuleCat.{0} R)
  let MX := Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
  let MY := Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)
  apply T.selectBaseChange R f
  · exact P.leftUnitor ≪≫ P.rightUnitor.symm
  · have left (F : MX) := P.map_isZero (((evaluation MX MX).obj F).map_isZero (isZero_zero _))
    have right (F : MX) := ((evaluation MY MY).obj (P.obj F)).map_isZero (isZero_zero _)
    exact NatIso.ofComponents (fun F ↦ (left F).iso (right F)) fun {F G} _ ↦ (left F).eq_of_src _ _

/-- An arithmetic chart only needs the commuting square to the two affine
spaces. Its selector pulls back exactly to the specified geometric one.
The comparison covers all transitions of a coefficient diagram. -/
def chartSelectorBaseChange {E K : Type} [Field E] [Field K] [IsAlgClosed K] [Algebra E K] [IsGalois E K]
    {n : ℕ} (S : Set (Vec K n)) (stable : ∀ (σ : K ≃ₐ[E] K) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    {X Y : Scheme.{0}} (a : X ⟶ Spec (.of (Poly E n))) (π : Y ⟶ Spec (.of (fourierComponentRing S))) (f : Y ⟶ X)
    (square : f ≫ a = supportChartMap S π ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap E K))))
    (R : Type) [CommRing R] :
    ((canonicalSupportCut E S (n+1)).pull a).selector R ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅
      arithmeticPullback f (ModuleCat.{0} R) ⋙ chartSelector S π R := by
  let T := (canonicalSupportCut E S (n+1)).pull a
  have eq : T.pull f = chartSupportCut S π := by
    rw [show T = _ from rfl,OpenClosedCut.pull_comp,square,← OpenClosedCut.pull_comp,canonicalSupportCut_baseChange S stable]
    rfl
  exact T.selectorBaseChange f R ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun t ↦ t.selector R) eq))

end DimensionGrowth.Deligne
