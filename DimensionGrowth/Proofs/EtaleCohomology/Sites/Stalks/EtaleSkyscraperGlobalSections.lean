/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperCoordinates
public import Mathlib.Algebra.DirectSum.Basic

/-! The global sections of a sum of closed-point skyscrapers on a
quasi-compact scheme are the ordinary direct sum of the point groups.
The identification records the coefficient at each individual point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped DirectSum
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct

variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) (A : ι → AddCommGrpCat.{0})
local notation "P" i:max => Scheme.pointSmallEtale (p i)
local notation "D" => fun i ↦ (P i).skyscraperSheaf (A i)
local notation "F" => ∐ (D)
local notation "B" => baseObject X
local notation "π" => skyscraperCoordinate p A

/-- A geometric point has a unique lift to the terminal test object. -/
def skyscraperBaseSection (i : ι) : ((D) i).obj.obj (op B) ≃+ A i := by
  let b : (P i).fiber.obj B := Over.homMk (p i) (Category.comp_id _)
  letI : Unique ((P i).fiber.obj B) := ⟨⟨b⟩,fun z ↦ Over.OverMorphism.ext (by
    change z.left = p i
    exact (Category.comp_id z.left).symm.trans (Over.w z))⟩
  exact (productUniqueIso (fun _ : (P i).fiber.obj B ↦ A i)).addCommGroupIsoToAddEquiv

open Classical in
/-- A finite point cycle defines a section by summing its skyscraper inclusions. -/
def skyscraperCycleSection : (⨁ i, (A i : Type)) →+ (F).obj.obj (op B) :=
  DirectSum.toAddMonoid fun i ↦ ((Sigma.ι (D) i).hom.app (op B)).hom.comp
    (skyscraperBaseSection p A i).symm.toAddMonoidHom

/-- The coefficient of the resulting section is the given point coefficient. -/
theorem skyscraperCycleSection_coordinate (d : ⨁ i, (A i : Type)) (i : ι) :
    skyscraperBaseSection p A i ((π i).hom.app (op B) (skyscraperCycleSection p A d)) = d i := by
  classical
  induction d using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [skyscraperCycleSection, DirectSum.toAddMonoid_of]
    by_cases h : j = i
    · subst j
      have eq := congrArg (fun m : (D) i ⟶ (D) i ↦ m.hom.app (op B)
        ((skyscraperBaseSection p A i).symm x)) (coordinate_ι_self p A i)
      exact (congrArg (skyscraperBaseSection p A i) eq).trans
        (((skyscraperBaseSection p A i).apply_symm_apply x).trans (DirectSum.of_eq_same (β := fun i ↦ (A i : Type)) i x).symm)
    · have eq := congrArg (fun m : (D) j ⟶ (D) i ↦ m.hom.app (op B)
        ((skyscraperBaseSection p A j).symm x)) (coordinate_ι_ne p A h)
      exact (congrArg (skyscraperBaseSection p A i) eq).trans
        ((map_zero _).trans (DirectSum.of_eq_of_ne (β := fun i ↦ (A i : Type)) j i x (Ne.symm h)).symm)
  | add x y hx hy => rw [map_add,map_add,map_add,DirectSum.add_apply,hx,hy]

variable [∀ i, IsClosedImmersion (p i)] [CompactSpace X]
  (distinct : Function.Injective fun i ↦ p i default)

include distinct in
theorem skyscraperCycleSection_bijective : Function.Bijective (skyscraperCycleSection p A) := by
  classical
  constructor
  · intro x y h
    ext i
    simpa only [skyscraperCycleSection_coordinate] using
      congrArg (fun z ↦ skyscraperBaseSection p A i ((π i).hom.app (op B) z)) h
  · intro z
    have : CompactSpace (baseObject X).left := inferInstanceAs (CompactSpace X)
    obtain ⟨s,hs⟩ := skyscraperSum_section_finiteSupport p A distinct B z
    refine ⟨∑ i ∈ s, DirectSum.of (fun i ↦ (A i : Type)) i
      (skyscraperBaseSection p A i ((π i).hom.app (op B) z)),?_⟩
    calc
      _ = ∑ i ∈ s, (Sigma.ι (D) i).hom.app (op B) ((π i).hom.app (op B) z) := by
        simp only [skyscraperCycleSection,map_sum,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
      _ = _ := (skyscraperTruncate_apply p A B s z).symm.trans hs

/-- Ordinary global cohomology in degree zero, expressed as finite point cycles. -/
def skyscraperSumGlobalCycles : Sheaf.H.{0} (F) 0 ≃+ ⨁ i, (A i : Type) :=
  let t : IsTerminal B := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  (Sheaf.H.equiv₀ (F) t).trans
    (AddEquiv.ofBijective (skyscraperCycleSection p A) (skyscraperCycleSection_bijective p A distinct)).symm

end DimensionGrowth.EtaleCompactSections
