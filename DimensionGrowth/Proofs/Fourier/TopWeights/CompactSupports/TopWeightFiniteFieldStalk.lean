/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactRowPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPartStalkCompactSupport

/-! Over the spectrum of a finite field the geometric fibre has one
geometric section. The finite étale block decomposition consequently
identifies the whole compact degree-zero Frobenius with the stalk action. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable (R : Type) [CommRing R] {E Ω : Type} [Field E] [Fintype E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]
    (p q : ℕ) [Fact p.Prime] [CharP E p] [CharP Ω p] (card : Fintype.card E = p^q)
local notation "P" => Spec (.of E)
local notation "Y" => Over.mk (𝟙 (P))
local notation "J" => CompactificationOf.ofProper (𝟙 (P))
local notation "x₀" => 𝟙 (P)
local notation "hx" => Category.comp_id (𝟙 (P))
local notation "st" x:arg => rationalPointStalkFunctor.{0,0} R Ω x
local notation "φ" x:arg => geometricFrobeniusStalkFunctor (ModuleCat.{1} R) Ω p q card x
local notation "H" => compactSupportSheafCohomology R (𝟙 (P)) (J) Ω 0
local notation "Fr" => compactSupportSheafFrobenius R (𝟙 (P)) (J) Ω p q card 0
local notation "π" => pullback.snd (𝟙 (P)) (specAlgebraMap E Ω)
local notation "h₀" => DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) 0

/-- The genuine stalk and compact degree zero over the finite field are
naturally isomorphic, with the geometric (inverse arithmetic) Frobenius. -/
theorem finiteFieldStalk_compactFrobenius :
    ∃ e : (st (x₀)) ≅ (H), (φ (x₀)) ≫ e.hom = e.hom ≫ (Fr) := by
  classical
  let y : EtaleSections (π) := ⟨rationalPointBaseChangeLift (Y) Ω (x₀) (hx),
    rationalPointBaseChangeLift_snd _ _ _ _⟩
  let : Unique (EtaleSections (π)) := {
    default := y
    uniq := fun a ↦ Subtype.ext ((cancel_mono (π)).mp (a.property.trans y.property.symm)) }
  let block : restrictionSections R (Y) Ω (etaleSectionObj _ y) ≅ restrictionSections R (Y) Ω (baseChangeTop (Y) Ω) :=
    { hom := blockInclusion R (Y) Ω y
      inv := blockRestriction R (Y) Ω y
      hom_inv_id := blockInclusion_comp_blockRestriction_self R (Y) Ω y
      inv_hom_id := by
        calc
          _ = ∑ z, blockRestriction R (Y) Ω z ≫ blockInclusion R (Y) Ω z :=
            (Finset.sum_eq_single y (fun z _ hz ↦ (hz (Subsingleton.elim z y)).elim)
              (fun h ↦ (h (Finset.mem_univ _)).elim)).symm
          _ = _ := sum_blockRestriction_comp_blockInclusion R (Y) Ω }
  let point := rationalPointSectionsStalkIso R (Y) Ω (x₀) (hx)
  let zero := geometricFibreCohomologyZeroNatIso R (Y) Ω
  let proper := Functor.isoWhiskerLeft (sheafSingleComplex R)
    (Functor.isoWhiskerRight (compactSupportFrobeniusFunctorIsoOfIsProper R (x₀) (J) Ω) (h₀))
  refine ⟨point.symm ≪≫ block ≪≫ zero.symm ≪≫ proper.symm,NatTrans.ext (funext fun M ↦ ?_)⟩
  have a := geometricFrobeniusStalkFunctor_comp_rationalPointSectionsStalkIso_inv R (Y) Ω (x₀) (hx) p q card M
  have b := (NatTrans.congr_app (blockInclusion_comp_sectionsTwistEndo_of_eq R (Y) Ω p q card y
    (rationalPointBaseChangeLift_comp_geometricFrobeniusBaseChange (Y) Ω (x₀) (hx) p q card).symm) M).symm
  have c := comp_inv_eq_inv_comp_of_hom_comm (zero.app M) (zero.app M) _ _
    (geometricFibreCohomologyZeroIso_hom_frobenius R (Y) Ω p q card M)
  have pr := congrArg (h₀).map (compactSupportFrobeniusCohomologyIsoOfIsProper_hom_frobenius R
    (x₀) (J) Ω p q card ((sheafSingleComplex R).obj M))
  simp only [Functor.map_comp] at pr
  have d := comp_inv_eq_inv_comp_of_hom_comm (proper.app M) (proper.app M) _ _ pr
  exact comm_comp_of_comm a (comm_comp_of_comm b (comm_comp_of_comm c d))

/-- At an E-valued parameter on an arbitrary scheme, the same comparison
computes the point action directly on an arithmetic sheaf on the base. -/
theorem parameterStalk_compactFrobenius {X : Scheme.{0}} (u : Spec (.of E) ⟶ X) :
    ∃ e : (st u) ≅ etaleModuleInverseImage.{0,0} R u ⋙ (H),
      (φ u) ≫ e.hom = e.hom ≫ Functor.whiskerLeft (etaleModuleInverseImage.{0,0} R u) (Fr) := by
  let base := rationalPointStalkPullbackIso R u Ω (x₀) u (Category.id_comp _)
  obtain ⟨e,he⟩ := finiteFieldStalk_compactFrobenius R (Ω:=Ω) p q card
  refine ⟨base.symm ≪≫ Functor.isoWhiskerLeft _ e,NatTrans.ext (funext fun M ↦ ?_)⟩
  have c := geometricFrobeniusStalkFunctor_comp_rationalPointStalkPullbackIso_hom R u Ω (x₀) u
    (Category.id_comp _) p q card M
  exact comm_comp_of_comm (comp_inv_eq_inv_comp_of_hom_comm (base.app M) (base.app M) _ _ c)
    (NatTrans.congr_app he ((etaleModuleInverseImage.{0,0} R u).obj M))

end DimensionGrowth.Deligne
