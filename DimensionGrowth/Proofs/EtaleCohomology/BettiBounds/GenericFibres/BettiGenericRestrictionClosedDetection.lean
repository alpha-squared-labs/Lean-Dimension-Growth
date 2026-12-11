/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PunctualSectionsCompactSupport

/-! Detection of a bounded-below complex supported on a divisor by sheaves
on that divisor, placed in single degrees. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {B : Type*} [Category* B] (M : B ⥤ C)

/-- If every cohomology sheaf comes from the smaller category, its shifted
objects suffice to test vanishing. Boundedness below supplies the first degree. -/
theorem isZero_of_supported_tests (K : DerivedCategory.Plus C)
    (hs : ∀ q : ℤ, M.essImage ((homologyFunctor C q).obj K))
    (ht : ∀ (q : ℤ) (G : B), Subsingleton ((singleFunctor C q).obj (M.obj G) ⟶ K)) :
    IsZero K := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  obtain ⟨a, ha⟩ := K.property
  have lower (n : ℕ) : K.IsGE (a + n) := by
    induction n with
    | zero => simpa using (isGE_ι_obj_iff K a).1 ha
    | succ n ih =>
      let q : ℤ := a + n
      have hq : K.IsGE q := ih
      let A := (t.truncLE q).obj K
      let u : A ⟶ K := (t.truncLEι q).app K
      let H := homologyFunctor C q
      have iu : IsIso (H.map u) := isIso_homologyMap_truncLEι_app K q q le_rfl
      obtain ⟨F,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE A q
      obtain ⟨G,⟨g⟩⟩ := hs q
      let hF : F ≅ H.obj K :=
        ((singleFunctorCompHomologyFunctorIso q).app F).symm ≪≫ H.mapIso e.symm ≪≫ asIso (H.map u)
      let v : (singleFunctor C q).obj (M.obj G) ≅ A :=
        (singleFunctor C q).mapIso (g ≪≫ hF.symm) ≪≫ e.symm
      have zu : u = 0 := (cancel_epi v.hom).1 (by simpa using (ht q G).elim (v.hom ≫ u) 0)
      have z : IsZero (H.obj K) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_epi (H.map u)]
        simp [zu]
      apply (isGE_iff ..).2
      intro i hi
      by_cases eq : i = q
      · simpa [eq] using z
      · exact (isGE_iff K q).1 hq i (by dsimp [q] at *; omega)
  have every (q : ℤ) : IsZero ((homologyFunctor C q).obj K) :=
    (isGE_iff K _).1 (lower (q-a+1).toNat) q (by omega)
  have : K.IsLE 0 := (isLE_iff K 0).2 fun q _ ↦ every q
  have : K.IsGE 1 := (isGE_iff K 1).2 fun q _ ↦ every q
  exact t.isZero K 0 1

/-- For a complementary open and closed pair, vanishing on the open and
orthogonality to all shifted closed direct images detect the zero complex. -/
theorem isZero_of_open_and_closed_tests (Λ : Type) [CommRing Λ] {X Z U : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))
    (ho : ∀ q : ℤ, IsZero ((etaleModuleInverseImage.{0,0} Λ j).obj
      ((homologyFunctor _ q).obj K)))
    (hc : ∀ (q : ℤ) (G : EtaleModules.{0,0} Λ Z), Subsingleton
      ((singleFunctor _ q).obj ((etaleModuleDirectImage.{0,0} Λ i).obj G) ⟶ K)) : IsZero K := by
  apply isZero_of_supported_tests (etaleModuleDirectImage.{0,0} Λ i) K _ hc
  intro q
  let F := (homologyFunctor _ q).obj K
  have := isIso_closedPart_unit_of_isZero_inverseImage Λ j i hij F (ho q)
  exact ⟨(etaleModuleInverseImage.{0,0} Λ i).obj F,
    ⟨(asIso ((etaleModuleInverseImageAdj.{0,0} Λ i).unit.app F)).symm⟩⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
