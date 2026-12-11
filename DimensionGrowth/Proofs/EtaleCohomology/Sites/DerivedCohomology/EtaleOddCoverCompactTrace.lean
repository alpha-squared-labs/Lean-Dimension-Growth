/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverModuleTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactPermutationExtension
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilProductSheets
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree

/-! The trace after restriction along a finite étale cover is multiplication
by its degree. For odd covers the mod-two scalar summand splits, before
and after extension by zero. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (V : S.Etale) {T : S.Etale} {I : Type} [Fintype I]
  (sheet : I → (T ⟶ V)) (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
local notation "J" => S.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- The restriction of a section to the cover, viewed as a sheaf
homomorphism to the direct image of the restriction. -/
def finiteCoverModuleDiagonal (F : Sheaf J M) : F ⟶ (coverDirectImage M V).obj (F.over V) := by
  refine ⟨{ app := fun W ↦ F.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op
            naturality := ?_ }⟩
  intro W Z f
  change F.obj.map f.unop.op ≫ F.obj.map (prod.snd : V ⨯ Z.unop ⟶ Z.unop).op =
    F.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op ≫ F.obj.map (prod.map (𝟙 V) f.unop).op
  rw [← F.obj.map_comp,← F.obj.map_comp,← op_comp,← op_comp,prod.map_snd]

/-- The sheaf trace of the diagonal is multiplication by the number of
sheets. The coefficient module need not be constant. -/
theorem finiteCoverModuleDiagonal_trace (F : Sheaf J M) :
    finiteCoverModuleDiagonal V F ≫ finiteCoverModuleTrace V sheet surj enum F = Fintype.card I • 𝟙 F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  let G := underlyingAbelian F
  change finiteCoverTraceSection V sheet surj enum G W.unop (G.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op b) =
    Fintype.card I • b
  apply coverSections_ext surj G
  intro Z a t
  rw [finiteCoverTraceSection_restrict V sheet surj enum G a t,map_nsmul]
  simp only [← Functor.map_comp_apply,← op_comp,prod.lift_snd,Finset.sum_const,Finset.card_univ]

local notation "F₂" => ZMod 2
local notation "L" => (constantSheaf J (ModuleCat.{0} F₂)).obj (ModuleCat.of F₂ F₂)
local notation "P" => coverPermutationSheaf F₂ V

/-- Over F₂ the sheet sum is a left inverse to the diagonal for a
cover of odd degree. -/
theorem finiteCoverModuleDiagonal_oddTrace (odd : Odd (Fintype.card I))
    (F : Sheaf J (ModuleCat.{0} F₂)) :
    finiteCoverModuleDiagonal V F ≫ finiteCoverModuleTrace V sheet surj enum F = 𝟙 F := by
  rw [finiteCoverModuleDiagonal_trace]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change Fintype.card I • b = b
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  obtain ⟨k,h⟩ := odd
  have two : (2 : ZMod 2) = 0 := by decide
  simp [h,two]

variable [IsFinite V.hom]
/-- An odd finite étale cover exhibits the scalar sheaf as a retract
of its actual permutation sheaf. -/
def oddCoverScalarRetract (odd : Odd (Fintype.card I)) : Retract L P := by
  let e := permutationDirectImageIso F₂ V surj sheet enum
  refine ⟨finiteCoverModuleDiagonal V L ≫ e.inv,e.hom ≫ finiteCoverModuleTrace V sheet surj enum L,?_⟩
  rw [Category.assoc,Iso.inv_hom_id_assoc,finiteCoverModuleDiagonal_oddTrace V sheet surj enum odd]

variable {X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]

/-- Compact cohomology of an odd cover's permutation coefficients
surjects onto scalar compact cohomology in every degree. -/
theorem oddCover_compactTrace_surjective (odd : Odd (Fintype.card I)) (n : ℕ) :
    Function.Surjective (compactEvaluation j (oddCoverScalarRetract V sheet surj enum odd).r n) := by
  let e := oddCoverScalarRetract V sheet surj enum odd
  intro x
  refine ⟨compactEvaluation j e.i n x,?_⟩
  rw [← compactEvaluation_comp_apply,e.retract,compactEvaluation_id_apply]

local notation "LX" => constantModTwoModule X
local notation "PX" => coverPermutationSheaf F₂ ((openSite j).obj V)
local notation "E" => extensionByZero j F₂
local notation "forgetAb" => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} F₂) Ab)
local notation "H" => (forgetAb) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 2

include sheet surj enum in
/-- A nonzero compact class on the base gives an actual nonzero value
of an ambient scalar functional for any odd covering. -/
theorem oddCover_ambient_nonzero (odd : Odd (Fintype.card I))
    {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [Finite {x : X // x ∉ Set.range j}] (z : compactCohomology j L 2) (nz : z ≠ 0) :
    ∃ (a : PX ⟶ LX) (y : (H).obj PX), (H).map a y ≠ 0 := by
  let e := oddCoverScalarRetract V sheet surj enum odd
  let p := openPermutationExtensionIso (R := F₂) j V
  let N := ModuleCat.of F₂ F₂
  let inc : (E).obj L ⟶ LX := (E).map (constantOpenRestriction j N).hom ≫ (openLocalization j LX).f
  let up := (E).map e.i ≫ p.hom
  let down := p.inv ≫ (E).map e.r ≫ inc
  have fac : up ≫ down = inc := by
    change ((E).map e.i ≫ p.hom) ≫ p.inv ≫ (E).map e.r ≫ inc = inc
    rw [Category.assoc,Iso.hom_inv_id_assoc,← (E).map_comp_assoc,e.retract,(E).map_id,Category.id_comp]
  have ne : (H).map inc z ≠ 0 := by
    intro hz
    apply nz
    apply (compactConstantCohomology_finiteBoundary j f N 0).injective
    rw [map_zero]
    change Sheaf.H.map ((forgetAb).map ((E).map (constantOpenRestriction j N).hom) ≫
      (forgetAb).map (openLocalization j LX).f ≫ (constantUnderlyingAbelian (X := X) N).hom) 2 z = 0
    rw [← Category.assoc,← Functor.map_comp,Sheaf.H.map_comp_apply]
    exact (congrArg (Sheaf.H.map (constantUnderlyingAbelian (X := X) N).hom 2) hz).trans (map_zero _)
  refine ⟨down,(H).map up z,fun h ↦ ne ?_⟩
  simpa only [← Functor.map_comp_apply,fac] using h

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance (priority := 3000) : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance (priority := 3000) : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "C" => parameterCompactification κ D
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "P" => coverPermutationSheaf (ZMod 2) ((openSite (C).j).obj Y)
local notation "H" => sheafCompose (C).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat.{0}) ⋙
  Sheaf.functorH.{0} (C).Xbar.smallEtaleTopology 2

/-- The full geometric product covering has odd degree 3q. Its scalar
permutation sheaf on the actual parameter line unconditionally admits a
form with a nonzero value in cohomological degree two. -/
theorem modTwoProductCover_ambient_nonzero :
    ∃ (a : P ⟶ constantModTwoModule (C).Xbar) (y : (H).obj P), (H).map a y ≠ 0 := by
  obtain ⟨T,_,sur,sheet,enum⟩ := modTwoProductCoverSheets (inc m) (inc d) (inc e) k
  have char : ringChar k ≠ 2 := by
    intro h
    have hz := CharP.cast_eq_zero k (ringChar k)
    rw [h] at hz
    exact NeZero.ne (2:k) (by simpa using hz)
  have odd : Odd (Fintype.card (Fin 3 × Fin (Fintype.card k))) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (by decide : Odd 3).mul (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two char))
  have : Finite {x : (C).Xbar // x ∉ Set.range (C).j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  let deg := ParameterProjectiveLine.parameterOpenCompactDegree κ D (discriminant_ne_zero _ _ _)
  exact oddCover_ambient_nonzero Y sheet sur enum (C).j odd (C).p (deg.symm 1)
    (fun h ↦ one_ne_zero ((deg.apply_symm_apply 1).symm.trans ((congrArg deg h).trans (map_zero deg))))

end DimensionGrowth.FixedSquareEllipticOpen
