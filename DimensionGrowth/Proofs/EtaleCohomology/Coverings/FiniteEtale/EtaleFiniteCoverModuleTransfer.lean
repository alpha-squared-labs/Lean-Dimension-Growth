/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationDirectImage

/-! The finite-cover transfer on module sheaves and its action as a
compact-cohomology functional on the represented permutation sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R] (V : S.Etale)
  {T : S.Etale} {I : Type} [Fintype I] (sheet : I → (T ⟶ V))
  (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
local notation "J" => S.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{0}
local notation "L" => (constantSheaf (J) M).obj (ModuleCat.of R R)
local notation "D" => coverDirectImage M V

/-- The sheet sum is linear over the coefficient ring. Its underlying
abelian-group homomorphism is the finite-cover sheaf transfer. -/
def finiteCoverModuleTrace (F : Sheaf (J) M) : (D).obj (F.over V) ⟶ F := by
  let tr := finiteCoverTrace V sheet surj enum (underlyingAbelian F)
  refine ⟨{ app := fun W ↦ ModuleCat.ofHom
              { toFun := tr.hom.app W
                map_add' := (tr.hom.app W).hom.map_add
                map_smul' := fun r x ↦ ?_ }
            naturality := ?_ }⟩
  · exact congrArg (fun h ↦ h.hom.app W x)
      (finiteCoverTrace_natural V sheet surj enum (underlyingAbelian F) (coefficientEnd F r).asHom)
  · intro W N h
    apply ModuleCat.hom_ext
    exact LinearMap.ext (tr.hom.naturality_apply h)

theorem finiteCoverModuleTrace_forget (F : Sheaf (J) M) :
    (sheafCompose (J) (forget₂ M Ab)).map (finiteCoverModuleTrace V sheet surj enum F) =
      finiteCoverTrace V sheet surj enum (underlyingAbelian F) := by
  apply Sheaf.hom_ext
  ext W x
  rfl

variable [IsFinite V.hom]

/-- An endomorphism of the restricted constant sheaf supplies a weight
on the cover; transfer then gives a genuine functional on the base
permutation sheaf. A component projection is one such weight. -/
def weightedCoverTransfer (w : (L).over V ⟶ (L).over V) : coverPermutationSheaf R V ⟶ L :=
  (permutationDirectImageIso R V surj sheet enum).hom ≫
    (D).map w ≫ finiteCoverModuleTrace V sheet surj enum (L)

/-- The compact action of a weighted functional separates into passage
to the direct image, action of its weight and the sheet sum. -/
theorem compactEvaluation_weightedCoverTransfer {X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]
    (w : (L).over V ⟶ (L).over V) (n : ℕ)
    (x : moduleCohomology ((extensionByZero j R).obj (coverPermutationSheaf R V)) n) :
    compactEvaluation j (weightedCoverTransfer V sheet surj enum w) n x =
      compactEvaluation j (finiteCoverModuleTrace V sheet surj enum (L)) n
        (compactEvaluation j ((D).map w) n
          (compactEvaluation j (permutationDirectImageIso R V surj sheet enum).hom n x)) := by
  unfold weightedCoverTransfer
  rw [compactEvaluation_comp_apply, compactEvaluation_comp_apply]

end DimensionGrowth.EtaleCompactSections
