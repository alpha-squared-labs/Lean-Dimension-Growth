/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoverTopTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
public import TauCeti.CategoryTheory.Sites.Preadditive
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Products

/-! Compact cohomology of a finite free constant coefficient module. Restriction of
scalars commutes with extension by zero, since coinduction is its right adjoint
and acts sectionwise. This gives the additive coordinate decomposition for the
actual finite group ring of the pencil in every cohomological degree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
variable {A R : Type} [CommRing A] [CommRing R] (h : A →+* R)

def coinductionAdj (S : Scheme.{0}) :
    sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h) ⊣
      sheafCompose S.smallEtaleTopology (ModuleCat.coextendScalars h) :=
  ((ModuleCat.restrictCoextendScalarsAdj.{0,0,0} h).whiskerRight S.Etaleᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

/-- The scalar restriction on the open and on the compactification is the
sectionwise functor, including for a coefficient ring which is not flat. -/
def compactRestrictScalarsIso :
    extensionByZero j R ⋙ sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} h) ≅
      sheafCompose U.smallEtaleTopology (ModuleCat.restrictScalars.{0} h) ⋙ extensionByZero j A :=
  ((extensionByZeroAdjunction (R := R) j).comp (coinductionAdj h X)).leftAdjointUniq
    ((coinductionAdj h U).comp (extensionByZeroAdjunction (R := A) j))

abbrev constantCompacts (A : Type) [CommRing A] (n : ℕ) :=
  constantSheaf U.smallEtaleTopology (ModuleCat.{0} A) ⋙ extensionByZero j A ⋙
    sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} A) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology n

/-- Compact cohomology with constant coefficients agrees additively after
restricting scalars on the coefficient module. -/
def constantCompactRestriction (M : ModuleCat.{0} R) (n : ℕ) :
    (constantCompacts j R n).obj M ≅ (constantCompacts j A n).obj ((ModuleCat.restrictScalars h).obj M) := by
  let F := forget₂ (ModuleCat.{0} A) AddCommGrpCat.{0}
  let H := sheafCompose X.smallEtaleTopology F ⋙ Sheaf.functorH.{0} X.smallEtaleTopology n
  let c := (constantSheaf U.smallEtaleTopology (ModuleCat.{0} R)).obj M
  let e := (compactRestrictScalarsIso j h).app c
  let f := (constantCommuteCompose U.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).app M
  exact H.mapIso e ≪≫ (extensionByZero j A ⋙ H).mapIso f

/-- The coordinate isomorphism is valid in any additive functor on modules.
Its last term is the ordinary pointwise product of abelian groups. -/
def cohomologyProduct {I : Type} [Finite I] (F : ModuleCat.{0} A ⥤ AddCommGrpCat.{0})
    [F.Additive] (v : I → ModuleCat.{0} A) : F.obj (ModuleCat.of A (∀ i, v i)) ≅
      AddCommGrpCat.of (∀ i, F.obj (v i)) := by
  letI : PreservesLimit (Discrete.functor v) F := preservesProduct_of_preservesBiproduct F
  exact F.mapIso (ModuleCat.piIsoPi v).symm ≪≫ PreservesProduct.iso F v ≪≫
    limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone (fun i ↦ F.obj (v i)))

open ArtinSchreierTwist.FiniteCoefficients

/-- Every coefficient in the regular group ring gives one copy of compact
cohomology with coefficients in the base ring. -/
def compactGroupRingCoordinates (k : Type) [Field k] [Fintype k] (A : Type) [CommRing A] (n : ℕ) :
    (constantCompacts j (Ring k A) n).obj (ModuleCat.of (Ring k A) (Ring k A)) ≅
      AddCommGrpCat.of (Multiplicative k → (constantCompacts j A n).obj (ModuleCat.of A A)) := by
  let h := algebraMap A (Ring k A)
  let F := constantCompacts j A n
  let v : Multiplicative k → ModuleCat.{0} A := fun _ ↦ ModuleCat.of A A
  let M := (ModuleCat.restrictScalars h).obj (ModuleCat.of (Ring k A) (Ring k A))
  let b := (MonoidAlgebra.coeffLinearEquiv A (S := A) (M := Multiplicative k)).trans
    (Finsupp.linearEquivFunOnFinite A A (Multiplicative k))
  let l : M ≃ₗ[A] (∀ i, v i) :=
    { __ := b.toAddEquiv
      map_smul' := fun a x ↦ by
        let t : Ring k A := x
        change b (algebraMap A (Ring k A) a * t) = a • b t
        rw [← Algebra.smul_def]
        exact b.map_smul a t }
  let c : M ≅ ModuleCat.of A (∀ i, v i) := l.toModuleIso
  letI : (extensionByZero j A).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
  letI : PreservesBinaryBiproducts (extensionByZero j A) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : (extensionByZero j A).Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : F.Additive := inferInstanceAs (constantCompacts j A n).Additive
  exact constantCompactRestriction j h _ n ≪≫ F.mapIso c ≪≫ cohomologyProduct F v

end DimensionGrowth.EtaleCompactSections
