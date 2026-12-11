/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDecidedCutComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClopenDecomposition

/-! Glue comparisons of module-sheaf functors from a finite disjoint open
cover by the sum of the extension-by-zero counits, naturally on all arrows. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom Deligne
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
    {I : Type} [Fintype I] (U : I → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
local notation "Sh" => ModSheaf X R
local notation "part" i:arg => etaleModuleOpenRestriction (U i).ι R ⋙ extensionByZero (U i).ι R
local notation "ε" i:arg => (extensionByZeroAdjunction (R := R) (U i).ι).counit
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem map_singleSummand {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasFiniteBiproducts C] [HasFiniteBiproducts E] (G : C ⥤ E) [G.Additive] (D : I → C) (i : I)
    (vanish : ∀ j, j ≠ i → IsZero (G.obj (D j))) : IsIso (G.map (biproduct.ι D i)) := by
  have inc := Stacks.EtaleCohomology.isIso_biproduct_ι_of_isZero (G.obj ∘ D) i vanish
  have eq : G.map (biproduct.ι D i) = biproduct.ι (G.obj ∘ D) i ≫ (G.mapBiproduct D).inv :=
    (biproduct.ι_desc (fun j ↦ G.map (biproduct.ι D j)) i).symm
  rw [eq]
  infer_instance

include cover disj in
private def disjointPartsIso (A : (Sh) ⥤ (Sh)) :
    (⨁ fun i ↦ A ⋙ (part i)) ≅ A := by
  let D (i : I) := A ⋙ (part i)
  let desc : (⨁ D) ⟶ A := biproduct.desc (fun i ↦ Functor.whiskerLeft A (ε i))
  have iso (F : Sh) : IsIso (desc.app F) := by
    apply (geometricStalks_conservative.isIso_iff _).mpr
    intro x
    obtain ⟨i,hi⟩ := cover x
    let S := geometricStalks X R x
    let eval : ((Sh) ⥤ (Sh)) ⥤ ModuleCat.{0} R := (evaluation (Sh) (Sh)).obj F ⋙ S
    have : S.Additive := S.additive_of_preserves_binary_products
    have : eval.Additive := inferInstanceAs (((evaluation (Sh) (Sh)).obj F) ⋙ S).Additive
    have := Functor.preservesFiniteBiproductsOfAdditive eval
    have vanish (j : I) (hne : j ≠ i) : IsZero (eval.obj (D j)) := by
      apply extensionByZero_boundary
      rw [Scheme.Opens.range_ι]
      exact fun hx ↦ (Set.disjoint_left.mp (TopologicalSpace.Opens.coe_disjoint.mpr (disj hne))) hx hi
    have : IsIso (eval.map (biproduct.ι D i)) := map_singleSummand eval D i vanish
    have mem : geometricPoint x default ∈ Set.range (U i).ι := by rw [geometricPoint_image,Scheme.Opens.range_ι]; exact hi
    have comp : IsIso (eval.map (biproduct.ι D i) ≫ eval.map desc) := by
      rw [←Functor.map_comp]
      change IsIso (eval.map (biproduct.ι D i ≫ biproduct.desc _))
      rw [biproduct.ι_desc]
      exact localization_interior_isIso (U i).ι (A.obj F) (geometricPoint x) mem
    exact IsIso.of_isIso_comp_left (eval.map (biproduct.ι D i)) (eval.map desc)
  have : IsIso desc := NatIso.isIso_of_isIso_app _
  exact asIso desc

include cover disj in
/-- On a disjoint finite open cover the local natural comparisons have
no overlap conditions and determine an isomorphism of functors. -/
def disjointCut_glue {A B : (Sh) ⥤ (Sh)}
    (iso : ∀ i, A ⋙ arithmeticPullback (U i).ι (ModuleCat.{0} R) ≅
      B ⋙ arithmeticPullback (U i).ι (ModuleCat.{0} R)) : A ≅ B := by
  let localIso (i : I) := arithmeticPullbackOpenRestriction (ModuleCat.{0} R) (U i).ι
  let cmp (i : I) : A ⋙ (part i) ≅ B ⋙ (part i) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft A (localIso i).symm ≪≫ iso i ≪≫
      Functor.isoWhiskerLeft B (localIso i)) (extensionByZero (U i).ι R)
  exact (disjointPartsIso U cover disj A).symm ≪≫ biproduct.mapIso cmp ≪≫ disjointPartsIso U cover disj B

end DimensionGrowth.EndpointOrthogonality
