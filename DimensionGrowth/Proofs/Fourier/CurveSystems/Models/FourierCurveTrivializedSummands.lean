/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveOddCharacterCover
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField

/-! On a rational two-puncture cover of odd degree the first compact
cohomology test also applies to nontrivial simple residual systems of
arbitrary rank that become constant on that cover. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
variable (V : U.Etale) {T : U.Etale} {I : Type} [Fintype I]
    (sheet : I → (T ⟶ V)) (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
local notation "ModS" => ModuleCat.{0} S
local notation "L" => (constantSheaf U.smallEtaleTopology ModS).obj (ModuleCat.of S S)
local notation "F" => fourierCompactModuleFunctor j S 1

include sheet surj enum in
theorem GenericCurveLocalSystem.compactOne_of_trivializedSummands
    (A : GenericCurveLocalSystem K j ρ) (simple : ρ.IsIrreducible) (nt : ∃ g,ρ g ≠ 1)
    (i : V.left ⟶ binaryProjectiveLine K) [IsOpenImmersion i]
    (f : binaryProjectiveLine K ⟶ binaryProjectiveLine K) [IsFinite f] (sq : IsPullback V.hom i j f)
    (down : Option Unit ≃ punctures K j) (up : Option Unit ≃ punctures K i)
    (odd : Odd (Fintype.card I)) {J : Type} [Fintype J]
    (e : A.F.over V ≅ ⨁ (fun _ : J ↦ (L).over V)) :
    Subsingleton ((F).obj A.F) := by
  classical
  let P := coverDirectImage ModS V
  let Q := fun _ : J ↦ (L).over V
  let tr := finiteCoverModuleTrace V sheet surj enum (L)
  let d := finiteCoverModuleDiagonal V A.F ≫ P.map e.hom
  let t := P.map e.inv ≫ finiteCoverModuleTrace V sheet surj enum A.F
  have dt : d ≫ t = 𝟙 _ := by
    dsimp only [d,t]
    rw [Category.assoc,←Category.assoc (P.map e.hom),←P.map_comp,e.hom_inv_id,P.map_id,Category.id_comp,
      finiteCoverModuleDiagonal_trace]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Fintype.card I • x = x
    rw [←Nat.cast_smul_eq_nsmul S]
    obtain ⟨r,hr⟩ := odd
    have two : (2:S) = 0 := by exact_mod_cast CharP.cast_eq_zero S 2
    simp [hr,two]
  have : IsIso ((F).map tr) := rationalCover_twoPuncture_traceIso j V sheet surj enum i f sq down up odd
  have zero (a : J) : (F).map (d ≫ P.map (biproduct.π Q a)) = 0 := by
    apply (cancel_mono ((F).map tr)).mp
    rw [←Functor.map_comp,A.homToConstant_eq_zero simple nt ((d ≫ P.map (biproduct.π Q a)) ≫ tr),Functor.map_zero,zero_comp]
  have : P.IsRightAdjoint := (coverRestrictionAdjunction ModS V).isRightAdjoint
  have : P.Additive := P.additive_of_preserves_binary_products
  have dec : (∑ a : J, P.map (biproduct.π Q a) ≫ P.map (biproduct.ι Q a)) = 𝟙 _ := by
    simp only [←P.map_comp,←P.map_sum,biproduct.total,P.map_id]
  have fd : (F).map d = 0 := by
    calc
      _ = (F).map (d ≫ ∑ a : J, P.map (biproduct.π Q a) ≫ P.map (biproduct.ι Q a)) := by rw [dec,Category.comp_id]
      _ = 0 := by
        simp only [Preadditive.comp_sum,Functor.map_sum,←Category.assoc]
        apply Finset.sum_eq_zero
        intro a _
        rw [Functor.map_comp,zero,zero_comp]
  have idZero : 𝟙 ((F).obj A.F) = 0 := by rw [←(F).map_id,←dt,Functor.map_comp,fd,zero_comp]
  exact ⟨fun x y ↦ (ConcreteCategory.congr_hom idZero x).trans (ConcreteCategory.congr_hom idZero y).symm⟩

/-- A nontrivial simple system with odd geometric monodromy has zero first
compact group when its kernel cover is a twice-punctured projective line. -/
theorem GenericCurveLocalSystem.compactOne_of_oddRationalKernel [FiniteDimensional S W]
    (A : GenericCurveLocalSystem K j ρ) (simple : ρ.IsIrreducible) (nt : ∃ g,ρ g ≠ 1)
    (odd : Odd ρ.ker.index) (down : Option Unit ≃ punctures K j)
    (compactification : A.RationalTwoPunctureKernel) :
    Subsingleton ((F).obj A.F) := by
  classical
  have : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ (inferInstance : IrreducibleSpace U)
  obtain ⟨Y,y,gal,degree,stab⟩ := A.exists_kernelCover
  have : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y inferInstance
  obtain ⟨i,hi,f,hf,sq,⟨up⟩⟩ := compactification Y y gal stab
  let H := constantSheaf U.smallEtaleTopology ModS
  let V := (finiteEtaleToEtale U).obj Y
  let R := U.smallEtaleTopology.overPullback ModS V
  let c := H ⋙ R
  let Q := fun _ : Fin (finrank S W) ↦ ModuleCat.of S S
  let v := (Module.finBasis S W).equivFun
  let e := A.constantOn_kernelCover Y y fun g h ↦ (stab g).mp h
  let split : A.F.over V ≅ ⨁ fun _ : Fin (finrank S W) ↦ (L).over V :=
    e ≪≫ c.mapIso (v.toModuleIso ≪≫ (ModuleCat.biproductIsoPi Q).symm) ≪≫ c.mapBiproduct Q
  have card := EtaleFundamentalGroup.card_aut_eq_card_fiber_of_isGalois (curveGeometricGenericPoint K j) Y
  have : Finite (Aut Y) := Finite.of_equiv ((finiteEtaleFiberFintypeFunctor U (curveGeometricGenericPoint K j)).obj Y) <|
    (PreGaloisCategory.evaluationEquivOfIsGalois (finiteEtaleFiberFintypeFunctor U (curveGeometricGenericPoint K j)) Y y).symm
  let _ := Fintype.ofFinite (Aut Y)
  have ho : Odd (Fintype.card (Aut Y)) := by rwa [←Nat.card_eq_fintype_card,card,degree]
  exact A.compactOne_of_trivializedSummands V (fun a : Aut Y ↦ (finiteEtaleToEtale U).map a.asIso.hom)
    (fun z ↦ surjective_of_finiteEtale Y z) (galoisCover_deck_enumerates Y) simple nt i f sq down up ho split

end DimensionGrowth.Fourier
