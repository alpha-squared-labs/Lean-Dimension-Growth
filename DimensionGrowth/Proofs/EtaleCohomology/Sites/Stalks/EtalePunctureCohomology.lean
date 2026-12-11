/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Category.Grp.Projective
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-! Cohomology contributed by closed geometric punctures. The skyscraper
of a small abelian group at a point of the small étale site is acyclic in
all positive degrees. Consequently the quotient supported at finitely
many such points in the localization sequence contributes only in
degrees zero and one of the comparison of open and complete curves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

variable {X : Scheme.{0}} (Φ : GrothendieckTopology.Point.{0} X.smallEtaleTopology)
set_option quotPrecheck false in
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" => X.smallEtaleTopology
set_option quotPrecheck false in
local notation "Sky" => Φ.skyscraperSheafFunctor (A := Ab)

private theorem productConstant_epi {M N : Ab} (f : M ⟶ N) [Epi f] (ι : Type) :
    Epi (Limits.Pi.map (fun _ : ι ↦ f)) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let w : Z ⟶ ∏ᶜ (fun _ : ι ↦ N) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
  let l : Z ⟶ ∏ᶜ (fun _ : ι ↦ M) := Pi.lift fun i ↦ Projective.factorThru (w ≫ Pi.π _ i) f
  have eq : l ≫ Limits.Pi.map (fun _ : ι ↦ f) = w := by
    apply Pi.hom_ext
    intro i
    simp [l]
  refine ⟨l (ULift.up 1), (ConcreteCategory.congr_hom eq (ULift.up 1)).trans ?_⟩
  change (1 : ℤ) • x = x
  exact one_zsmul x

private theorem skyscraper_preservesEpi : (Sky).PreservesEpimorphisms where
  preserves {M N} f hf := by
    let v := (Sky).map f
    have : ∀ U, Epi (v.hom.app U) := fun U ↦ productConstant_epi f (Φ.fiber.obj U.unop)
    have : Epi v.hom := NatTrans.epi_of_epi_app _
    exact inferInstanceAs (Epi v)

/-- On the small étale site a geometric point contributes no positive
degree cohomology with any prescribed abelian coefficient group. -/
theorem skyscraper_positiveCohomology (M : Ab) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (Φ.skyscraperSheaf M) (n+1)) := by
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let T := (constantSheaf J Ab).obj Z
  let F := Φ.sheafFiber (A := Ab)
  have : F.Additive := F.additive_of_preserves_binary_products
  have : (Sky).Additive := (Sky).additive_of_preserves_binary_products
  have : (Sky).PreservesEpimorphisms := skyscraper_preservesEpi Φ
  have : (Sky).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : PreservesFiniteColimits (Sky) := Functor.preservesFiniteColimits_of_preservesHomology _
  have : Projective (F.obj T) := Projective.of_iso (Φ.sheafFiberConstantSheafIso Z).symm inferInstance
  have : Subsingleton (Abelian.Ext.{0} (F.obj T) M (n+1)) :=
    Abelian.Ext.subsingleton_of_projective _ _ _
  exact (Φ.skyscraperSheafAdjunction.extEquiv (X := T) (Y := M) (n := n+1)).symm.injective.subsingleton

/-- The same vanishing for all the punctures simultaneously. Each stalk
group is arbitrary, and repeated or empty lists of points are allowed. -/
theorem boundaryProduct_positiveCohomology {ι : Type} [Finite ι]
    (point : ι → GrothendieckTopology.Point.{0} J) (A : ι → Ab) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (∏ᶜ fun i ↦ (point i).skyscraperSheaf (A i)) (n+1)) := by
  let G := Sheaf.functorH.{0} J (n+1)
  let D := fun i ↦ (point i).skyscraperSheaf (A i)
  let := Fintype.ofFinite ι
  have : PreservesLimit (Discrete.functor D) G := preservesProduct_of_preservesBiproduct G
  have z (i : ι) : IsZero (G.obj (D i)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr (skyscraper_positiveCohomology (point i) (A i) n)
  have vanish : IsZero (∏ᶜ fun i ↦ G.obj (D i)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ (fun i ↦ (z i).eq_of_tgt _ _)
  exact AddCommGrpCat.subsingleton_of_isZero
    (vanish.of_iso (asIso (piComparison G D)))

/-- The map from the open extension to the complete curve induces an
isomorphism in degrees at least two once the quotient is the sum of
the geometric puncture sheaves in its localization sequence. -/
theorem cohomology_bijective_of_punctureQuotient {ι : Type} [Finite ι]
    (point : ι → GrothendieckTopology.Point.{0} J) (A : ι → Ab)
    {S : ShortComplex (Sheaf J Ab)} (short : S.ShortExact)
    (boundary : S.X₃ ≅ ∏ᶜ fun i ↦ (point i).skyscraperSheaf (A i)) (n : ℕ) :
    Function.Bijective (Sheaf.H.map S.f (n+2)) := by
  have van (i : ℕ) : Subsingleton (Sheaf.H.{0} S.X₃ (i+1)) := by
    let e := (Sheaf.functorH.{0} J (i+1)).mapIso boundary
    have : Subsingleton ↑((Sheaf.functorH.{0} J (i+1)).obj (∏ᶜ fun j ↦ (point j).skyscraperSheaf (A j))) :=
      boundaryProduct_positiveCohomology point A i
    exact ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).injective.subsingleton
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ short x hx (n₀ := n+1) rfl
    rw [← hb,(van n).elim b 0,map_zero]
  · intro x
    exact Sheaf.H.longSequence_exact₂ short x ((van (n+1)).elim _ 0)

end DimensionGrowth.EtaleCompactSections
