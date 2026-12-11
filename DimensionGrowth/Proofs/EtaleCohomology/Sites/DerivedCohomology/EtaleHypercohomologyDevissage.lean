/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.Homology.Devissage.HomologicalNatTransFiveLemma
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Dévissage of restriction on derived Hom from a fixed source. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
namespace DimensionGrowth.DerivedHomRestriction
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w} D]
  (F : DerivedCategory C ⥤ DerivedCategory D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
  (A : DerivedCategory C)

private def homComparison :
    preadditiveCoyoneda.obj (op A) ⟶ F ⋙ preadditiveCoyoneda.obj (op (F.obj A)) where
  app _ := AddCommGrpCat.ofHom F.mapAddHom
  naturality _ _ f := by ext g; exact F.map_comp g f

private def comparisonLocus : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∀ n : ℤ, IsIso ((homComparison F A).app (K⟦n⟧))

private instance : (comparisonLocus F A).IsClosedUnderIsomorphisms where
  of_iso e h n := (NatTrans.isIso_app_iff_of_iso _ ((shiftFunctor _ n).mapIso e)).mp (h n)

private instance : (comparisonLocus F A).IsStableUnderShift ℤ where
  isStableUnderShiftBy k := ⟨fun K h n ↦
    (NatTrans.isIso_app_iff_of_iso _ ((shiftFunctorAdd' _ k n (k+n) rfl).app K)).mp (h (k+n))⟩

private instance : (comparisonLocus F A).IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := by
    apply ObjectProperty.le_isoClosure
    exact StacksDraft.HomologicalDevissage.isIso_app_shift_obj₃ (homComparison F A) T.invRotate
      (inv_rot_of_distTriang _ hT) ((comparisonLocus F A).le_shift (-1 : ℤ) _ h₃) h₁

omit [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] in
/-- Bijectivity of the map on Hom is invariant under isomorphisms of both endpoints. -/
theorem map_bijective_of_iso {A A' B B' : DerivedCategory C} (u : A ≅ A') (v : B ≅ B')
    (h : Function.Bijective (F.map : (A ⟶ B) → _)) :
    Function.Bijective (F.map : (A' ⟶ B') → _) := by
  apply (Function.Bijective.of_comp_iff _ (u.homCongr v).bijective).mp
  have eq : (F.map : (A' ⟶ B') → _) ∘ (u.homCongr v) =
      ((F.mapIso u).homCongr (F.mapIso v)) ∘ F.map := by
    funext x
    simp [Iso.homCongr]
  rw [eq]
  exact ((F.mapIso u).homCongr (F.mapIso v)).bijective.comp h

omit [F.Additive] [F.IsTriangulated] in
/-- Simultaneous translation of source and target preserves the Hom comparison. -/
theorem map_bijective_shift {A B : DerivedCategory C} (n : ℤ)
    (h : Function.Bijective (F.map : (A ⟶ B) → _)) :
    Function.Bijective (F.map : (A⟦n⟧ ⟶ B⟦n⟧) → _) := by
  let Λ := shiftFunctor (DerivedCategory C) n
  let targetShift := shiftFunctor (DerivedCategory D) n
  let u := ((F.commShiftIso n).app A).symm
  let v := ((F.commShiftIso n).app B).symm
  apply (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful Λ).map_bijective A B)).mp
  have eq : (F.map : (A⟦n⟧ ⟶ B⟦n⟧) → _) ∘ Λ.map = (u.homCongr v) ∘ targetShift.map ∘ F.map := by
    funext x
    change F.map (x⟦n⟧') = (F.commShiftIso n).hom.app A ≫ (F.map x)⟦n⟧' ≫ (F.commShiftIso n).inv.app B
    rw [← reassoc_of% (Functor.commShiftIso_hom_naturality F x n), Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [eq]
  exact (u.homCongr v).bijective.comp (((Functor.FullyFaithful.ofFullyFaithful targetShift).map_bijective (F.obj A) (F.obj B)).comp h)

/-- A comparison on all shifts of the cohomology sheaves of a bounded complex
implies the derived-Hom comparison on the complex. -/
theorem map_bijective_of_bounded (K : DerivedCategory C) (a : ℤ) (n : ℕ)
    (lo : K.IsGE a) (hi : K.IsLE (a + (n : ℤ)))
    (h : ∀ (j : ℤ), a ≤ j → j ≤ a + (n : ℤ) → ∀ k : ℤ, Function.Bijective
      (F.map : (A ⟶ ((singleFunctor C 0).obj ((homologyFunctor C j).obj K))⟦k⟧) → _)) :
    Function.Bijective (F.map : (A ⟶ K) → _) := by
  let θ := homComparison F A
  have all := (comparisonLocus F A).prop_of_isGE_of_isLE a n K lo hi
    (fun j hj hj' k ↦ (ConcreteCategory.isIso_iff_bijective (θ.app _)).mpr (h j hj hj' k))
  have hK : IsIso (θ.app K) := (NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorZero _ ℤ).app K)).mp (all 0)
  exact (ConcreteCategory.isIso_iff_bijective (θ.app K)).mp hK

private theorem postcomp_truncation_bijective {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (T : Triangle (DerivedCategory B)) (hT : T ∈ distTriang _) (U : DerivedCategory B) (m : ℤ)
    (low : U.IsLE m) (high : T.obj₃.IsGE (m+1)) :
    Function.Bijective (fun h : U ⟶ T.obj₁ ↦ h ≫ T.mor₁) := by
  refine ⟨fun x y eq ↦ ?_, fun y ↦ ?_⟩
  · change x ≫ T.mor₁ = y ≫ T.mor₁ at eq
    obtain ⟨z,hz⟩ := T.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang _ hT)
      (x-y : U ⟶ T.invRotate.obj₂) (by change (x-y) ≫ T.mor₁ = 0; rw [Preadditive.sub_comp, eq, sub_self])
    have zero := TStructure.t.zero_of_isLE_of_isGE z m (m+2) (by omega) low
      (TStructure.t.isGE_shift T.obj₃ (m+1) (-1) (m+2) (by omega))
    exact sub_eq_zero.mp (hz.trans (by rw [zero, Limits.zero_comp]))
  · obtain ⟨x,hx⟩ := T.coyoneda_exact₂ hT y (TStructure.t.zero_of_isLE_of_isGE _ m (m+1) (by omega) low high)
    exact ⟨x,hx.symm⟩

/-- For a connective complex only the first m+1 cohomology objects contribute to Hom
from a source concentrated in degrees at most m, for any left t-exact comparison. -/
theorem map_bijective_of_connective (K : DerivedCategory C) (m : ℕ) (connective : K.IsGE 0)
    (src : A.IsLE m) (dst : (F.obj A).IsLE m)
    (leftExact : ∀ (L : DerivedCategory C) (q : ℤ), L.IsGE q → (F.obj L).IsGE q)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ m → ∀ k : ℤ, Function.Bijective
      (F.map : (A ⟶ ((singleFunctor C 0).obj ((homologyFunctor C j).obj K))⟦k⟧) → _)) :
    Function.Bijective (F.map : (A ⟶ K) → _) := by
  let t := TStructure.t (C := C)
  let T := (t.triangleLTGE ((m:ℤ)+1)).obj K
  have hT := t.triangleLTGE_distinguished ((m:ℤ)+1) K
  let ι := (t.truncLTι ((m:ℤ)+1)).app K
  have bound : T.obj₁.IsLE (0+(m:ℤ)) := t.isLE_truncLT_obj _ _ _ (by omega)
  have hU := map_bijective_of_bounded F A T.obj₁ 0 m (by dsimp [T,t]; infer_instance) bound (by
    intro j hj hj' k
    have hjm : j ≤ (m:ℤ) := by omega
    have iso : IsIso ((homologyFunctor C j).map ι) :=
      isIso_homologyMap_mor₁_of_isGE₃ _ hT j ((m:ℤ)+1) inferInstance (by omega)
    let e := (shiftFunctor _ k).mapIso ((singleFunctor C 0).mapIso (asIso ((homologyFunctor C j).map ι)))
    exact (ConcreteCategory.isIso_iff_bijective ((homComparison F A).app _)).mp
      ((NatTrans.isIso_app_iff_of_iso (homComparison F A) e).mpr
        ((ConcreteCategory.isIso_iff_bijective _).mpr (h j hj hjm k))))
  have l := postcomp_truncation_bijective T hT A m src (by dsimp [T,t]; infer_instance)
  have r := postcomp_truncation_bijective (F.mapTriangle.obj T) (F.map_distinguished T hT) (F.obj A) m dst
    (leftExact _ _ (by dsimp [T,t]; infer_instance))
  apply (Function.Bijective.of_comp_iff (F.map : (A ⟶ K) → _) l).mp
  exact (show (F.map : (A ⟶ K) → _) ∘ (fun x : A ⟶ T.obj₁ ↦ x ≫ ι) =
    (fun y ↦ y ≫ F.map ι) ∘ F.map from funext fun x ↦ F.map_comp x ι) ▸ r.comp hU

end DimensionGrowth.DerivedHomRestriction
