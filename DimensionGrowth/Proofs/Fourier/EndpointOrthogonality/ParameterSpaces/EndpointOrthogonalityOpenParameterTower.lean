/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactLineOpenParameters
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperRefinementBaseChange

/-! Extension by zero of an open parameter family, with its original integral
coefficient diagram and all transition maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S B X V : Scheme.{0}} {j : B ⟶ S} {i : V ⟶ X} [IsOpenImmersion j] [IsOpenImmersion i]
    {p : X ⟶ S} {v : V ⟶ B} (sq : IsPullback v i j p) {R : Type} [CommRing R]
    {J : Type*} [Category* J] (F : J ⥤ ModSheaf V R)
local notation "ex" u:arg => extensionByZero u R
local notation "pb" u:arg => arithmeticPullback u (ModuleCat.{0} R)
local notation "H" u:arg d:arg => (push u R).rightDerived d

/-- On an open square, stalkwise vanishing off the parameter open
reconstructs the entire higher direct image as an extension by zero. -/
@[no_expose] def openParameterHigherTower (d : ℕ)
    (off : ∀ (z : J) (x : S), x ∉ Set.range j →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
        ((H p d).obj ((ex i).obj (F.obj z))))) :
    (F ⋙ ex i) ⋙ H p d ≅ (F ⋙ H v d) ⋙ ex j := by
  let A := F ⋙ ex i
  let T := A ⋙ H p d
  let J₀ := extensionByZeroAdjunction (R := R) j
  let I₀ := extensionByZeroAdjunction (R := R) i
  let co := Functor.whiskerLeft T J₀.counit
  have invertible (z : J) : IsIso (co.app z) := extensionByZeroCounit_isIso_of_boundary j _ (off z)
  have : IsIso co := NatIso.isIso_of_isIso_app co
  have invertibleUnit (L : ModSheaf V R) : IsIso (I₀.unit.app L) := localizationUnitIso i L
  have : IsIso I₀.unit := NatIso.isIso_of_isIso_app I₀.unit
  let a := Functor.isoWhiskerLeft T (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) j).symm
  let b := Functor.isoWhiskerLeft A (etaleParameterHigherIso sq R d)
  let c := Functor.isoWhiskerLeft A (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) i)
  let e : A ⋙ (pb i) ≅ F := c ≪≫ Functor.isoWhiskerLeft F (asIso I₀.unit).symm ≪≫ F.rightUnitor
  exact T.rightUnitor.symm ≪≫ (asIso co).symm ≪≫
    Functor.isoWhiskerRight (a ≪≫ b ≪≫ Functor.isoWhiskerRight e (H v d)) (ex j)

/-- The boundary criterion holds for every level of a torsion coefficient
diagram on a proper map covered by two relatively affine charts. -/
@[no_expose] def twoChartOpenParameterTower [IsProper p] (O W : X.Opens)
    [IsAffineHom (O.ι ≫ p)] [IsAffineHom (W.ι ≫ p)] (cover : O ⊔ W = ⊤)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0) (d : ℕ) :
    (F ⋙ ex i) ⋙ H p d ≅ (F ⋙ H v d) ⋙ ex j := by
  apply openParameterHigherTower sq F d
  intro z x hx
  obtain ⟨m,pos,kill⟩ := ann z
  have : NeZero m := ⟨pos.ne'⟩
  exact properTwoChartHigher_boundary_of_annihilator sq O W cover m (F.obj z) kill x hx d

/-- For a general proper map, its torsion base-change comparison suffices
for extension by zero along the parameter open, naturally in all levels. -/
@[no_expose] def properOpenParameterTower_of_baseChange
    (bc : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} p)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0) (d : ℕ) :
    (F ⋙ ex i) ⋙ H p d ≅ (F ⋙ H v d) ⋙ ex j := by
  apply openParameterHigherTower sq F d
  intro z x hx
  let t := geometricPoint x
  let w := pullback.fst p t
  let A := (ex i).obj (F.obj z)
  have disjoint (b : (pullback p t : Scheme.{0})) : w b ∉ Set.range i := by
    rintro ⟨a,ha⟩
    apply hx
    refine ⟨v a,?_⟩
    have left := congrArg (fun f : V ⟶ S ↦ f a) sq.w
    have right := congrArg (fun f : pullback p t ⟶ S ↦ f b) (pullback.condition (f := p) (g := t))
    exact left.trans ((congrArg p ha).trans (right.trans ((congrArg t (Subsingleton.elim _ default)).trans (geometricPoint_image x))))
  have zf : IsZero ((pb w).obj A) := by
    apply geometricStalks_conservative.isZero_iff.mpr
    intro b
    let a := geometricPoint b
    exact (extensionByZero_geometricBoundary i (F.obj z) (a ≫ w) (disjoint (a default))).of_iso
      ((arithmeticPointStalkIso (A := ModuleCat.{0} R) a w (a ≫ w) rfl).app A)
  obtain ⟨m,pos,kill⟩ := ann z
  have : (ex i).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  have : PreservesBinaryBiproducts (ex i) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ex i).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let η := stalkToFibre p A t d
  have : IsIso η := stalkToFibre_isIso_of_stacks095T p t bc A m pos (coefficientAnnihilator_map (ex i) kill) d
  let Γ := (sheafSections (pullback p t).smallEtaleTopology (ModuleCat.{0} R)).obj (Opposite.op (baseObject (pullback p t)))
  exact ((Γ.rightDerived d).map_isZero zf).of_iso (asIso η)

end DimensionGrowth.EndpointOrthogonality
