/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCharacterDescent
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationPrimeToP.GaloisCoverOfOpenNormal
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverSheets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTrivialization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.UnibranchConstantModuleFiltration
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.FieldTheory.Finite.Basic

/-! The kernel cover of a residual character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections Stacks.EtaleCohomology Stacks.GroupCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private theorem odd_index_ker_of_finrank_one {Γ : Type*} [Group Γ] {S : Type*} [Field S]
    [Finite S] [CharP S 2] {W : Type*} [AddCommGroup W] [Module S W] (τ : Representation S Γ W)
    (rank : finrank S W = 1) : Odd τ.ker.index := by
  classical
  let _ :=  Fintype.ofFinite S
  have : FiniteDimensional S W := Module.finite_of_finrank_eq_succ rank
  let e : W ≃ₗ[S] S := LinearEquiv.ofFinrankEq W S (by simpa using rank)
  let u : (Module.End S W)ˣ ≃* Sˣ := Units.mapEquiv
    ((e.conjRingEquiv.toMulEquiv.trans (RingEquiv.moduleEndSelf S).symm.toMulEquiv).trans
      (MulOpposite.opMulEquiv : S ≃* Sᵐᵒᵖ).symm)
  let χ := u.toMonoidHom.comp τ.asGroupHom
  have hker : χ.ker = τ.ker := by
    ext g
    change u (τ.asGroupHom g) = 1 ↔ τ g = 1
    rw [← map_one u,u.injective.eq_iff]
    exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
  have even := FiniteField.even_card_of_char_two (F := S) (ringChar.eq S 2)
  have card := Nat.card_eq_card_units_add_one (α := S)
  rw [Nat.card_eq_fintype_card] at card
  have odd : Odd (Nat.card Sˣ) := by rw [Nat.odd_iff]; omega
  rw [←hker,Subgroup.index_ker]
  exact odd.of_dvd_nat χ.range.card_subgroup_dvd_card

variable {K S : Type} [Field K] [Field S] [Finite S] [CharP S 2]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
local notation "η" => curveGeometricGenericPoint K j
local notation "π" => curveGenericMonodromy K j
local notation "G" => EtaleFundamentalGroup U (η)

/-- The degree of the geometric monodromy kernel cover equals the index of the kernel. -/
theorem GenericCurveLocalSystem.exists_kernelCover (A : GenericCurveLocalSystem K j ρ)
    [FiniteDimensional S W] :
    ∃ (Y : FiniteEtaleOver U) (y : (finiteEtaleFiberFunctor (η)).obj Y),
      PreGaloisCategory.IsGalois Y ∧ Nat.card ((finiteEtaleFiberFunctor (η)).obj Y) = ρ.ker.index ∧
      ∀ g : GeometricGroup K, (π) g • y = y ↔ ρ g = 1 := by
  classical
  have : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ (inferInstance : IrreducibleSpace U)
  have : Finite W := Module.finite_of_finite S
  obtain ⟨hk,ho⟩ := (genericCurveLocalSystem_iff K j ρ).mp ⟨A⟩
  obtain ⟨τ,hτ⟩ := curveGenericRepresentation_descends K j ρ hk
  have fac (g) : τ ((π) g) = ρ g := DFunLike.congr_fun hτ g
  have op (v : W) : IsOpen {σ | τ σ v = v} := by
    apply (curveGenericMonodromy_isQuotientMap K j).isOpen_preimage.mp
    change IsOpen {g | τ ((π) g) v = v}
    simpa only [fac] using ho v
  have H : IsOpen (τ.ker : Set G) := by
    have eq : (τ.ker : Set G) = ⋂ v : W, {g : G | τ g v = v} := by
      ext g
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      exact LinearMap.ext_iff
    rw [eq]
    exact isOpen_iInter_of_finite op
  obtain ⟨Y,y,gal,card,stab⟩ :=
    EtaleFundamentalGroup.exists_isGalois_card_fiber_eq_index_stabilizer_eq_of_isOpen
      (η) τ.ker (inferInstance : τ.ker.Normal) H
  have ker : ρ.ker = τ.ker.comap (π).toMonoidHom := by
    ext g
    exact Iff.of_eq (congrArg (· = 1) (fac g).symm)
  refine ⟨Y,y,gal,card.trans ?_,fun g ↦ ?_⟩
  · rw [ker]
    exact (τ.ker.index_comap_of_surjective (f := (π).toMonoidHom) (curveGenericMonodromy_surjective K j)).symm
  · change (π) g ∈ MulAction.stabilizer (G) y ↔ ρ g = 1
    rw [stab]
    exact Iff.of_eq (congrArg (· = 1) (fac g))

/-- The monodromy kernel of every residual rank-one system is represented by an actual
connected finite étale cover of odd degree. The displayed point has exactly the generic kernel
as its stabilizer, including for characters with non-full image. -/
theorem GenericCurveLocalSystem.exists_odd_kernelCover (A : GenericCurveLocalSystem K j ρ)
    (rank : finrank S W = 1) :
    ∃ (Y : FiniteEtaleOver U) (y : (finiteEtaleFiberFunctor (η)).obj Y),
      PreGaloisCategory.IsGalois Y ∧ Odd (Nat.card ((finiteEtaleFiberFunctor (η)).obj Y)) ∧
      ∀ g : GeometricGroup K, (π) g • y = y ↔ ρ g = 1 := by
  have : FiniteDimensional S W := Module.finite_of_finrank_eq_succ rank
  obtain ⟨Y,y,gal,card,stab⟩ := A.exists_kernelCover
  exact ⟨Y,y,gal,card ▸ odd_index_ker_of_finrank_one ρ rank,stab⟩

local notation "L" => (constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S S)
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (η) S

local instance (Z : Scheme.{0}) [h : IrreducibleSpace Z] :
    ConnectedSpace ((BigEtaleSite.ofSet ({Z} : Set Scheme.{0})).obj Z
      (BigEtaleSite.contains_ofSet _ (Set.mem_singleton Z))).obj :=
  @IrreducibleSpace.connectedSpace Z _ h

omit [Finite S] [CharP S 2] in
private theorem finrank_transport_module {Z : Scheme.{0}} [ConnectedSpace Z]
    {x x' : GeometricPoint Z} (h : x = x')
    (M : FiniteTypeContinuousModule.{0,1,1} S (EtaleFundamentalGroup Z x)) :
    finrank S (h ▸ M : FiniteTypeContinuousModule.{0,1,1} S
      (EtaleFundamentalGroup Z x')).obj.obj.obj.V = finrank S M.obj.obj.obj.V := by subst h; rfl

/-- A kernel cover makes the entire original finite-dimensional residual sheaf constant. -/
def GenericCurveLocalSystem.constantOn_kernelCover (A : GenericCurveLocalSystem K j ρ)
    [FiniteDimensional S W] (Y : FiniteEtaleOver U) [ConnectedSpace Y.left]
    (y : (finiteEtaleFiberFunctor (η)).obj Y)
    (stab : ∀ g : GeometricGroup K, (π) g • y = y → ρ g = 1) :
    A.F.over ((finiteEtaleToEtale U).obj Y) ≅ ((constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S W)).over ((finiteEtaleToEtale U).obj Y) := by
  have : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ (inferInstance : IrreducibleSpace U)
  let M := (D).functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩
  have kills (σ : G) (hσ : σ • y = y) : M.obj.obj.obj.ρ σ = 1 := by
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K j σ
    apply CategoryTheory.End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨v,rfl⟩ := A.linearFibre.surjective a
    change (M.obj.obj.obj.ρ ((π) g)).asHom.hom (A.linearFibre v) = A.linearFibre v
    rw [← A.linearEquivariant,stab g hσ]
    rfl
  let hf : finiteEtale Y.hom := Y.prop
  have : IsFinite Y.hom := hf.1
  have : Etale Y.hom := hf.2
  let t : GeometricPoint Y.left := ⟨(η).residueField,y.val⟩
  have ht : (η) = t.map Y.hom := by
    change (η) = ⟨(η).residueField,y.val ≫ Y.hom⟩
    rw [y.property]
  have : ConnectedSpace ((𝟭 Scheme).obj Y.left) := inferInstanceAs (ConnectedSpace Y.left)
  have : ConnectedSpace ((Functor.fromPUnit U).obj Y.right) := inferInstanceAs (ConnectedSpace U)
  let Yb : (B).Scheme := ⟨Y.left,contains_of_locallyOfFiniteType_of_quasiCompact (B) Y.hom (X).property⟩
  let g : Yb ⟶ (X) := ObjectProperty.homMk Y.hom
  let M' := (ht ▸ M : FiniteTypeContinuousModule.{0,1,1} S (EtaleFundamentalGroup U (t.map g.hom)))
  have htriv (τ : EtaleFundamentalGroup Y.left t) :
      M'.obj.obj.obj.ρ (etaleFundamentalGroupMap Y.hom t τ) = 1 := by
    apply rho_eqRec_eq_one_of_smul_eq S ht Y y (finiteEtaleOverSourcePoint hf t) HEq.rfl M kills
    change etaleFundamentalGroupMap Y.hom t τ ∈
      MulAction.stabilizer (EtaleFundamentalGroup U (t.map Y.hom)) (finiteEtaleOverSourcePoint hf t)
    rw [←range_etaleFundamentalGroupMap_eq_stabilizer]
    exact ⟨τ,rfl⟩
  let E₀ : ObjectProperty.FullSubcategory (ModuleCat.isFG.{1} S) := ⟨M'.obj.obj.obj.V,M'.property⟩
  let EL := (ModuleCat.uliftFunctor.{1,0} S).obj (ModuleCat.of S W)
  have : Module.Finite S E₀.obj := E₀.property
  have hm : finrank S E₀.obj = finrank S W :=
    (finrank_transport_module ht M).trans A.linearFibre.finrank_eq.symm
  have : Module.Free S E₀.obj := Module.Free.of_divisionRing S E₀.obj
  let e0 : E₀.obj ≃ₗ[S] W := LinearEquiv.ofFinrankEq _ _ (by simpa using hm)
  let c : (ModuleCat.uliftFunctor.{0,1} S).obj E₀.obj ≅ EL :=
    (ULift.moduleEquiv.trans (e0.trans ULift.moduleEquiv.symm)).toModuleIso
  let H := etaleModuleInverseImage.{0,0} S Y.hom
  let er := (representationSheafIsoFiniteTypeLocallyConstant (B) (X) (η) S).app M ≪≫
    (ObjectProperty.ι _).mapIso ((D).unitIso.app ⟨liftedResidualSystem A.F,A.lisse⟩).symm
  let top := constantSheaf Y.left.smallEtaleTopology (ModuleCat.{1} S)
  let a : H.obj (liftedResidualSystem A.F) ≅ top.obj EL := H.mapIso er.symm ≪≫
    eqToIso (congrArg _ (representationSheaf_obj_eqRec (B) (X) S ht M).symm) ≪≫
    (representationSheafPullbackIso (B) g S t).app M' ≪≫
    (representationSheaf (B) Yb t S).mapIso
      (finiteTypeContinuousModuleTrivialIsoRes S (etaleFundamentalGroupMap g.hom t) M' htriv).symm ≪≫
    (representationSheafTrivialIsoConstant (B) Yb t S).app E₀ ≪≫ top.mapIso c
  have : U.smallEtaleTopology.PreservesSheafification (ModuleCat.uliftFunctor.{1,0} S) :=
    EtaleSiteComparison.smallEtaleModuleLiftPreservesSheafification S U
  let b : H.obj (liftedResidualSystem ((constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S W))) ≅ top.obj EL :=
    H.mapIso ((constantCommuteCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)).app
      (ModuleCat.of S W)) ≪≫ (etaleModuleInverseImageConstantIso.{0,0} S Y.hom).app EL
  let V := (finiteEtaleToEtale U).obj Y
  let big := (overPullbackIsoConstantOfEtaleModuleInverseImage S V _ EL a).symm ≪≫
    overPullbackIsoConstantOfEtaleModuleInverseImage S V _ EL b
  apply (sheafToPresheaf _ _).preimageIso
  apply ((Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{1,0} S)).preimageIso
  exact (sheafToPresheaf _ _).mapIso big

/-- The monodromy kernel cover trivializes the original small residual sheaf as a line
over the same cover. -/
def GenericCurveLocalSystem.trivialOn_kernelCover (A : GenericCurveLocalSystem K j ρ)
    (rank : finrank S W = 1) (Y : FiniteEtaleOver U) [ConnectedSpace Y.left]
    (y : (finiteEtaleFiberFunctor (η)).obj Y)
    (stab : ∀ g : GeometricGroup K, (π) g • y = y → ρ g = 1) :
    A.F.over ((finiteEtaleToEtale U).obj Y) ≅ (L).over ((finiteEtaleToEtale U).obj Y) := by
  have : FiniteDimensional S W := Module.finite_of_finrank_eq_succ rank
  let e : W ≃ₗ[S] S := LinearEquiv.ofFinrankEq W S (by simpa using rank)
  let c := (constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).mapIso e.toModuleIso
  exact A.constantOn_kernelCover Y y stab ≪≫ (U.smallEtaleTopology.overPullback _ _).mapIso c

/-- All deck automorphisms of a connected Galois étale cover enumerate the entire geometric
fibre after pulling it back to itself, also at separably closed residue points. -/
theorem galoisCover_deck_enumerates {Z : Scheme.{0}} [ConnectedSpace Z]
    (Y : FiniteEtaleOver Z) [PreGaloisCategory.IsGalois Y] :
    enumeratesCoverSheets ((finiteEtaleToEtale Z).obj Y)
      (fun σ : Aut Y ↦ (finiteEtaleToEtale Z).map σ.asIso.hom) := by
  intro s y
  let a : (Spec (.of (SeparableClosure (Z.residueField s)))) ⟶ Y.left := y.left
  have : Inhabited (Spec (.of (SeparableClosure (Z.residueField s)))) :=  inferInstanceAs (Inhabited (PrimeSpectrum (SeparableClosure (Z.residueField s))))
  have : Subsingleton (Spec (.of (SeparableClosure (Z.residueField s)))) :=  inferInstanceAs (Subsingleton (PrimeSpectrum (SeparableClosure (Z.residueField s))))
  constructor
  · intro σ τ h
    exact aut_eq_of_comp_eq a (congrArg (fun m ↦ m.left) h)
  · intro z
    let b : (Spec (.of (SeparableClosure (Z.residueField s)))) ⟶ Y.left := z.left
    have hcomp : a ≫ Y.hom = b ≫ Y.hom := (Over.w y).trans (Over.w z).symm
    obtain ⟨σ,h,hmem⟩ := exists_aut_mem_agreeLocus a b hcomp default
    let O := Scheme.Hom.agreeLocus Y.hom (a ≫ σ.asIso.hom.left) b h
    have eqtop : O = ⊤ := top_unique (fun w _ ↦ (Subsingleton.elim default w) ▸ hmem)
    have : IsIso O.ι := by rw [eqtop]; exact (Spec (.of (SeparableClosure (Z.residueField s)))).topIso.isIso_hom
    refine ⟨σ,Over.OverMorphism.ext ?_⟩
    exact (cancel_epi O.ι).mp (Scheme.Hom.agreeLocus_ι_comp _ _ _ _)

/-- The geometric assertion about the compactification of the Galois cover of the
monodromy kernel on the original open. -/
@[expose] def GenericCurveLocalSystem.RationalTwoPunctureKernel (_A : GenericCurveLocalSystem K j ρ) : Prop :=
  ∀ (Y : FiniteEtaleOver U) (y : (finiteEtaleFiberFunctor (η)).obj Y),
    PreGaloisCategory.IsGalois Y → (∀ g : GeometricGroup K, (π) g • y = y ↔ ρ g = 1) →
    ∃ (i : Y.left ⟶ binaryProjectiveLine K) (_ : IsOpenImmersion i)
      (f : binaryProjectiveLine K ⟶ binaryProjectiveLine K) (_ : IsFinite f),
      IsPullback Y.hom i j f ∧ Nonempty (Option Unit ≃ punctures K i)

/-- With two punctures below, the only additional geometric conclusion needed for a
nontrivial rank-one residual system is the rational compactification with two punctures of
its monodromy kernel cover. The cover, trivialization, sheets and odd degree are intrinsic. -/
theorem GenericCurveLocalSystem.compactOne_of_rationalKernelCompactification [IsAlgClosed K] [NeZero (2:K)]
    (A : GenericCurveLocalSystem K j ρ) (rank : finrank S W = 1) (nt : ∃ g,ρ g ≠ 1)
    (down : Option Unit ≃ punctures K j) (compactification : A.RationalTwoPunctureKernel) :
    Subsingleton ((fourierCompactModuleFunctor j S 1).obj A.F) := by
  classical
  have : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ (inferInstance : IrreducibleSpace U)
  obtain ⟨Y,y,gal,odd,stab⟩ := A.exists_odd_kernelCover rank
  have : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y inferInstance
  obtain ⟨i,hi,f,hf,sq,⟨up⟩⟩ := compactification Y y gal stab
  have card := EtaleFundamentalGroup.card_aut_eq_card_fiber_of_isGalois (η) Y
  have : Finite (Aut Y) := Finite.of_equiv ((finiteEtaleFiberFintypeFunctor U (η)).obj Y) <|
    (PreGaloisCategory.evaluationEquivOfIsGalois (finiteEtaleFiberFintypeFunctor U (η)) Y y).symm
  let _ := Fintype.ofFinite (Aut Y)
  have ho : Odd (Fintype.card (Aut Y)) := by rwa [←Nat.card_eq_fintype_card,card]
  exact A.compactOne_of_twoPunctureTrivialization ((finiteEtaleToEtale U).obj Y)
    (fun σ : Aut Y ↦ (finiteEtaleToEtale U).map σ.asIso.hom)
    (fun z ↦ surjective_of_finiteEtale Y z) (galoisCover_deck_enumerates Y) rank nt i f sq
    down up ho (A.trivialOn_kernelCover rank Y y fun g h ↦ (stab g).mp h)

section Integral
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L₀ : E.curveSystem k P} {Q : CurveReduction E L₀} (D₀ : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
variable {N : Type} [AddCommGroup N] [Module (IsLocalRing.ResidueField Q.R) N]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) N]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) N}

/-- The actual first-rank conductor test on the twice-punctured coordinate line for
a nontrivial, locally tame residual character whose kernel has rational two-puncture compactification. -/
theorem CommonConductorCover.lowerRank_of_rankOne_rationalKernel
    (A : GenericCurveLocalSystem (Alg k) D₀.u σ)
    (h : GenericSubquotient (extendLattice (κ) Q.ρ) σ) (rank : finrank (κ) N = 1)
    (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (tame : ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k)) (C.w x) 1 ≤ (C.action h).ker)
    (down : Option Unit ≃ punctures (Alg k) D₀.u) (compactification : A.RationalTwoPunctureKernel) :
    C.lowerRank D₀ A h := by
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero oddChar)⟩
  have := A.compactOne_of_rationalKernelCompactification rank nt down compactification
  apply (C.lowerRank_iff_of_tame D₀ h A tame).mpr
  have card : Nat.card (punctures (Alg k) D₀.u) = 2 := by rw [←Nat.card_congr down,Finite.card_option]; simp
  rw [finrank_zero_of_subsingleton,card]
  norm_num
end Integral
end DimensionGrowth.Fourier
