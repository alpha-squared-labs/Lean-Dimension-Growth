/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativeRowFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteFieldStalk

/-! The action of the closed-point geometric Frobenius on compact direct
images of torsion diagrams, with coefficients and transition maps intact. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] (ρ : ℤ_[2] →+* R) {E Ω : Type} [Field E] [Fintype E]
    [Field Ω] [IsAlgClosed Ω] [Algebra E Ω] {X Y V : Scheme.{0}} [IsNoetherian V]
    {f : X ⟶ Y} {s : Spec (.of E) ⟶ Y} {t : V ⟶ X} {g : V ⟶ Spec (.of E)}
    (sq : IsPullback t g f s) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (J : CompactificationOf (Over.mk f)) (L : CompactificationOf (Over.mk g))
    (p q : ℕ) [Fact p.Prime] [CharP E p] [CharP Ω p] (card : Fintype.card E = p^q)
    {I : Type} [SmallCategory I] (D : I ⥤ EtaleModules.{0,0} R X)
    (tors : ∀ m, dyadicTorsionModules R X (D.obj m))
local notation "row" i:arg => D ⋙ lowerShriekHomology R f J (i:ℤ)
local notation "fibre" => D ⋙ etaleModuleInverseImage.{0,0} R t
local notation "stalk" => rationalPointStalkFunctor.{0,0} R Ω s
local notation "Fr" => geometricFrobeniusStalkFunctor (ModuleCat.{1} R) Ω p q card s

include sq ρ tors in
/-- The natural isomorphism is linear over the original coefficient ring and
conjugates the two geometric Frobenius endomorphisms on the entire diagram. -/
theorem relativeCompactRow_stalkFrobenius (i : ℕ) :
    ∃ e : (row i) ⋙ (stalk) ≅ (fibre) ⋙ compactSupportSheafCohomology R g L Ω (i:ℤ),
      Functor.whiskerLeft (row i) (Fr) ≫ e.hom = e.hom ≫
        Functor.whiskerLeft (fibre) (compactSupportSheafFrobenius R g L Ω p q card (i:ℤ)) := by
  obtain ⟨point,hp⟩ := parameterStalk_compactFrobenius R (Ω:=Ω) p q card s
  obtain ⟨base,hb⟩ := relativeCompactRow_pointFrobenius (Ω:=Ω) ρ sq J L p q card D tors i
  refine ⟨Functor.isoWhiskerLeft (row i) point ≪≫ base, NatTrans.ext (funext fun m ↦ ?_)⟩
  exact comm_comp_of_comm (NatTrans.congr_app hp ((row i).obj m)) (NatTrans.congr_app hb m)

end DimensionGrowth.Deligne
