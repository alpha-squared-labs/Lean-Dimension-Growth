/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveTwoPunctures
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveTopCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.ConstantSheafModuleDictionaryEtaleSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions
import Mathlib.RingTheory.SimpleModule.Basic

/-! Finite étale descent of the first compact group of a nontrivial geometric character. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections Stacks.EtaleCohomology Stacks.GroupCohomology
open Stacks.Cohomology.GlobalSections Stacks.ConstantSheaf
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {K S : Type} [Field K] [Field S] [Finite S] [CharP S 2]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
local notation "L" => (constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S S)
local notation "η" => curveGeometricGenericPoint K j
local notation "π" => curveGenericMonodromy K j
local notation "G" => EtaleFundamentalGroup U (η)
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (η) S
local notation "liftSheaf" => sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)
local notation "q" => Representation.trivial S (GeometricGroup K) S

local instance (Z : Scheme.{0}) [h : IrreducibleSpace Z] :
    ConnectedSpace ((BigEtaleSite.ofSet ({Z} : Set Scheme.{0})).obj Z (BigEtaleSite.contains_ofSet _ (Set.mem_singleton Z))).obj :=
  @IrreducibleSpace.connectedSpace Z _ h

omit [CharP S 2] in
/-- A nontrivial irreducible generic fibre forces every morphism of its small residual
sheaf to the original constant line to vanish. -/
theorem GenericCurveLocalSystem.homToConstant_eq_zero (A : GenericCurveLocalSystem K j ρ)
    (simple : ρ.IsIrreducible) (nt : ∃ g,ρ g ≠ 1) (m : A.F ⟶ L) : m = 0 := by
  have : U.smallEtaleTopology.PreservesSheafification (ModuleCat.uliftFunctor.{1,0} S) :=
    EtaleSiteComparison.smallEtaleModuleLiftPreservesSheafification S U
  let V := (ModuleCat.uliftFunctor.{1,0} S).obj (ModuleCat.of S S)
  have : Finite V := Finite.of_equiv S Equiv.ulift.symm
  let Z := constantSheafFiniteTypeLocallyConstantModuleEtaleSite (B) (X) S V
  let z := (constantCommuteCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)).app (ModuleCat.of S S)
  let H := (D).functor
  let src := H.obj ⟨liftedResidualSystem A.F,A.lisse⟩
  let tgt := H.obj Z
  let m' : liftedResidualSystem A.F ⟶ Z.obj := (liftSheaf).map m ≫ z.hom
  let a : src ⟶ tgt := H.map (ObjectProperty.homMk m')
  let f := a.hom.hom.hom.hom.hom
  have comm (g : GeometricGroup K) (v : W) : f (A.linearFibre (ρ g v)) = f (A.linearFibre v) := by
    rw [A.linearEquivariant]
    have eq := ConcreteCategory.congr_hom (a.hom.hom.hom.comm ((π) g)) (A.linearFibre v)
    have trivial : tgt.obj.obj.obj.ρ ((π) g) = 1 :=
      rho_eq_one_moduleSheafEquivalenceEtaleSite_constantSheaf (B) (X) S (η) V ((π) g)
    exact eq.trans (by change (tgt.obj.obj.obj.ρ ((π) g)).asHom.hom (f (A.linearFibre v)) = _; rw [trivial]; rfl)
  let r := f.comp A.linearFibre.toLinearMap
  let e := r.intertwiningMap_of_isIntertwiningMap ρ
    (Representation.trivial S (GeometricGroup K) tgt.obj.obj.obj.V) comm
  have zero : e = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero e with inj | he
    · obtain ⟨g,hg⟩ := nt
      exact False.elim (hg (LinearMap.ext fun v ↦ inj (comm g v)))
    · exact he
  have fa : a = 0 := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    obtain ⟨v,rfl⟩ := A.linearFibre.surjective t
    exact DFunLike.congr_fun zero v
  have : (ftlcProperty U S).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} U.smallEtaleTopology S
  have ma : m' = 0 := congrArg (fun t ↦ t.hom) ((H.map_eq_zero_iff).mp fa)
  apply ((liftSheaf).map_eq_zero_iff).mp
  apply (cancel_mono z.hom).mp
  rw [zero_comp]
  exact ma

local notation "ModS" => ModuleCat.{0} S
variable (V : U.Etale) {T : U.Etale} {I : Type} [Fintype I]
    (sheet : I → (T ⟶ V)) (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
local notation "traceLine" => finiteCoverModuleTrace V sheet surj enum L

/-- For an odd-degree finite étale trivialization, the diagonal and trace embed a
nontrivial simple character into the actual augmentation sheaf as a split summand. -/
def GenericCurveLocalSystem.augmentationRetract_of_oddTrivialization (A : GenericCurveLocalSystem K j ρ)
    (simple : ρ.IsIrreducible) (nt : ∃ g,ρ g ≠ 1)
    (odd : Odd (Fintype.card I)) (e : A.F.over V ≅ (L).over V) :
    Retract A.F (kernel (traceLine)) := by
  let iso := (coverDirectImage ModS V).mapIso e
  let a := finiteCoverModuleDiagonal V A.F ≫ iso.hom
  let b := iso.inv ≫ finiteCoverModuleTrace V sheet surj enum A.F
  have ident : a ≫ b = 𝟙 _ := by
    change (_ ≫ iso.hom) ≫ iso.inv ≫ _ = _
    rw [Category.assoc,iso.hom_inv_id_assoc,finiteCoverModuleDiagonal_trace]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change Fintype.card I • z = z
    rw [←Nat.cast_smul_eq_nsmul S]
    obtain ⟨n,h⟩ := odd
    have two : (2:S) = 0 := by exact_mod_cast CharP.cast_eq_zero S 2
    simp [h,two]
  let z := A.homToConstant_eq_zero simple nt (a ≫ traceLine)
  exact ⟨kernel.lift _ a z,kernel.ι _ ≫ b, by rw [kernel.lift_ι_assoc,ident]⟩

include sheet surj enum in
/-- A nontrivial rank-one sheaf trivialized by an odd rational étale cover of the
twice-punctured geometric line has vanishing first compact cohomology. -/
theorem GenericCurveLocalSystem.compactOne_of_twoPunctureTrivialization [IsAlgClosed K] [NeZero (2:K)]
    (A : GenericCurveLocalSystem K j ρ) (rank : finrank S W = 1) (nt : ∃ g,ρ g ≠ 1)
    (i : V.left ⟶ binaryProjectiveLine K) [IsOpenImmersion i]
    (f : binaryProjectiveLine K ⟶ binaryProjectiveLine K) [IsFinite f] (sq : IsPullback V.hom i j f)
    (down : Option Unit ≃ punctures K j) (up : Option Unit ≃ punctures K i)
    (odd : Odd (Fintype.card I)) (e : A.F.over V ≅ (L).over V) :
    Subsingleton ((fourierCompactModuleFunctor j S 1).obj A.F) := by
  have : FiniteDimensional S W := Module.finite_of_finrank_eq_succ rank
  have : IsSimpleModule S W := isSimpleModule_iff_finrank_eq_one.mpr rank
  have : Nontrivial W := IsSimpleModule.nontrivial S W
  have : Nontrivial (Subrepresentation ρ) := nontrivial_of_ne ⊥ ⊤ (fun eq ↦
    bot_ne_top (α:=Submodule S W) (congrArg Subrepresentation.toSubmodule eq))
  have simple : ρ.IsIrreducible := by
    refine ⟨fun Z ↦ (eq_bot_or_eq_top Z.toSubmodule).imp (fun hz ↦ ?_) fun hz ↦ ?_⟩
    · exact Subrepresentation.toSubmodule_injective hz
    · exact Subrepresentation.toSubmodule_injective hz
  exact rationalCover_twoPuncture_augmentationSummand j V sheet surj enum i f sq down up odd A.F
    (A.augmentationRetract_of_oddTrivialization V sheet surj enum
      simple nt odd e)

end DimensionGrowth.Fourier
