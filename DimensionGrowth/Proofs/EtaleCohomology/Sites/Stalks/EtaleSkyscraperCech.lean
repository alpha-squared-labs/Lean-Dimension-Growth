/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperCoordinates
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective

/-! Positive Čech cohomology of point sheaves on the small étale site.
Over an individual point a choice of lift contracts the Čech complex. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCompactSections

variable {C : Type*} [Category.{0} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {α : Type} (U : α → C) (P : GrothendieckTopology.Point.{0} J) (A : AddCommGrpCat.{0})

/-- The Čech complex of a geometric point sheaf is exact in positive degrees
as soon as some member of the cover has a lift of the point. -/
theorem pointSkyscraper_cechExact [PreservesFiniteProducts P.fiber]
    (lift : ∃ a, Nonempty (P.fiber.obj (U a))) (n : ℕ) :
    ((cechComplexFunctor U).obj (P.skyscraperSheaf A).obj).ExactAt (n+1) := by
  let M := piConst.obj A
  change ((cechComplexFunctor U).obj (P.fiber.op ⋙ M)).ExactAt (n+1)
  rw [Functor.exactAt_cechComplexFunctor_obj_comp_iff _ _ _ (fun _ _ ↦ inferInstance)]
  obtain ⟨a,⟨z⟩⟩ := lift
  let S := fun j ↦ P.fiber.obj (U j)
  exact ((quasiIso_cechAugmentation_iff S Types.isTerminalPUnit M).1
    (quasiIso_cechAugmentation_of_hom S Types.isTerminalPUnit M (i₀ := a)
      (TypeCat.ofHom fun _ ↦ z))).2 n

open AlgebraicGeometry HomologicalComplex
attribute [local instance] etaleAbelianCoproduct

section Sums
variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
  (A : ι → AddCommGrpCat.{0}) (distinct : Function.Injective fun i ↦ p i default)
  (L : C ⥤ X.Etale)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "D" => fun i ↦ (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)
local notation "F" => ∐ (D)
local notation "Q" => (Functor.whiskeringLeft _ _ AddCommGrpCat.{0}).obj L.op ⋙ cechComplexFunctor U
local notation "K" => (Q).obj (F).obj

private theorem cech_coordinates {G H : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}} (f : G ⟶ H)
    (d : ℕ) (a : Fin (d+1) → α) (x : ((Q).obj G).X d) :
    (Pi.π (fun b : Fin (d+1) → α ↦ H.obj (op (L.obj (∏ᶜ fun j ↦ U (b j))))) a) (((Q).map f).f d x) = f.app _ ((Pi.π (fun b : Fin (d+1) → α ↦ G.obj (op (L.obj (∏ᶜ fun j ↦ U (b j))))) a) x) :=
  ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π U _ (Functor.whiskerLeft L.op f) d a) x

include distinct in
/-- On a finite family with quasi-compact intersections, a single
finite set of point coordinates suffices for a whole Čech cochain. -/
theorem skyscraperSum_cech_finiteSupport [Fintype α] (d : ℕ)
    (qc : ∀ a : Fin (d+1) → α, CompactSpace (L.obj (∏ᶜ fun j ↦ U (a j))).left)
    (x : (K).X d) : ∃ s : Finset ι,
      (∑ i ∈ s, ((Q).map (Sigma.ι (D) i).hom).f d
        (((Q).map (skyscraperCoordinate p A i).hom).f d x)) = x := by
  classical
  let V (a : Fin (d+1) → α) := L.obj (∏ᶜ fun j ↦ U (a j))
  let coord (a : Fin (d+1) → α) : (F).obj.obj (op (V a)) := (Pi.π (fun b ↦ (F).obj.obj (op (V b))) a) x
  choose s hs using fun a ↦ @skyscraperSum_section_finiteSupport _ _ _ _ _ p A _ distinct (V a) (qc a) (coord a)
  let t := Finset.univ.biUnion s
  refine ⟨t,?_⟩
  apply Concrete.limit_ext
  rintro ⟨a⟩
  have incl : s a ⊆ t := fun i hi ↦ Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hi⟩
  have fixed : (skyscraperSumTruncate p A t).hom.app _ (coord a) = coord a := by
    calc
      _ = (skyscraperSumTruncate p A t).hom.app _ ((skyscraperSumTruncate p A (s a)).hom.app _ (coord a)) :=
        congrArg _ (hs a).symm
      _ = _ := (congrArg (fun m : F ⟶ F ↦ m.hom.app _ (coord a))
        (skyscraperSumTruncate_comp p A incl)).trans (hs a)
  change (Pi.π (fun b ↦ (F).obj.obj (op (V b))) a) _ = coord a
  rw [map_sum, ← fixed, skyscraperTruncate_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (cech_coordinates U L (Sigma.ι (D) i).hom d a _).trans
    (congrArg ((Sigma.ι (D) i).hom.app (op (V a)))
      (cech_coordinates U L (skyscraperCoordinate p A i).hom d a x))

include distinct in
/-- Finite support transfers positive Čech exactness from the individual
points to their sheaf coproduct, including on localized sites. -/
theorem skyscraperSum_cechExact_of_points [Fintype α] (n : ℕ)
    (qc : ∀ a : Fin ((n+1)+1) → α, CompactSpace (L.obj (∏ᶜ fun j ↦ U (a j))).left)
    (pts : ∀ i, ((Q).obj ((D) i).obj).ExactAt (n+1)) : (K).ExactAt (n+1) := by
  classical
  rw [exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),ShortComplex.ab_exact_iff]
  intro x hx
  obtain ⟨s,hs⟩ := skyscraperSum_cech_finiteSupport U p A distinct L (n+1) qc x
  let pr (i : ι) := (Q).map (skyscraperCoordinate p A i).hom
  let inc (i : ι) := (Q).map (Sigma.ι (D) i).hom
  have primitive (i : ι) : ∃ y, ((Q).obj ((D) i).obj).d n (n+1) y = (pr i).f (n+1) x := by
    have ex := (exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)).mp (pts i)
    exact (ShortComplex.ab_exact_iff _).mp ex _ (((pr i).comm_apply (n+1) (n+2) x).trans
      ((congrArg ((pr i).f (n+2)) hx).trans (map_zero _)))
  choose y hy using primitive
  refine ⟨∑ i ∈ s, (inc i).f n (y i),?_⟩
  change (K).d n (n+1) _ = x
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ ↦ ((inc i).comm_apply n (n+1) (y i)).trans
    (congrArg ((inc i).f (n+1)) (hy i)))).trans hs

end Sums
end DimensionGrowth.EtaleCompactSections
