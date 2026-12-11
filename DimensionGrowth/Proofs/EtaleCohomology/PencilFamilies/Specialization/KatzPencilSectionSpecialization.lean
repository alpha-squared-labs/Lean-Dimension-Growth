/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSectionRing
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.ProjectionFormulaInvertible.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorUnitSmul
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.LongExactSequence
import StacksFrontier.AlgebraicGeometry.ProperMapping.CoherenceClosure
import StacksFrontier.CategoryTheory.Abelian.CommutingFamilyTwistVanishing

/-! High twists and the cokernel of a parameter acting on a coherent sheaf, as
needed for the closed-fibre comparison in Katz's Hilbert-polynomial argument. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Ample
open Stacks.Cohomology.AffineBase (moduleGlobalSections)
open Stacks.AlgebraicGeometry.RelativeSerreVanishing (twistFunctor)
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R))
  (L : X.Modules) [IsInvertibleModule X L]

/-- Sections of the twist by the j-th power of the polarization, as modules
over the original affine base. -/
def twistedPencilSections (j : ℕ) : X.Modules ⥤ ModuleCat R :=
  twistFunctor L (j : ℤ) ⋙ moduleGlobalSections X ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

instance (j : ℕ) : (twistedPencilSections f L j).Additive := by
  let _ : (moduleGlobalSections X ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom).Additive :=
    ⟨fun {_ _ _ _} ↦ rfl⟩
  unfold twistedPencilSections
  let _ : (twistFunctor L (j : ℤ)).Additive := Stacks.AmpleCohomologicalCriterion.additive_tensorRight X _
  infer_instance

/-- Taking global sections after twisting a fixed short exact sequence by
sufficiently high powers is exact as soon as its kernel is coherent. -/
theorem eventually_shortExact_twistedPencilSections [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) {S : ShortComplex X.Modules} (hS : S.ShortExact) (hK : S.X₁.IsCoherent) :
    ∃ N : ℕ, ∀ j ≥ N, (S.map (twistedPencilSections f L j)).ShortExact := by
  obtain ⟨N, hN⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f S.X₁ L amp
  refine ⟨N, fun j hj ↦ ?_⟩
  let V := moduleGlobalSections X ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let _ : (twistFunctor L (j : ℤ)).Additive := Stacks.AmpleCohomologicalCriterion.additive_tensorRight X _
  let _ : V.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let T := S.map (twistFunctor L (j : ℤ))
  have ht : T.ShortExact := Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X _ hS
  obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono V).mp inferInstance T ht
  have surj := Stacks.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one X ⊤ ht (hN j 1 hj (by decide))
  change (T.map V).ShortExact
  exact { exact := he, mono_f := hm, epi_g := (ModuleCat.epi_iff_surjective _).mpr surj }

/-- For each morphism of coherent modules, the canonical comparison from the
cokernel on twisted global sections to the sections of the twisted sheaf
cokernel is an isomorphism in all sufficiently high degrees. -/
theorem eventually_isIso_twistedSections_cokernel [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) {A B : X.Modules} (a : A ⟶ B) (hA : A.IsCoherent) (hB : B.IsCoherent) :
    ∃ N : ℕ, ∀ j ≥ N, IsIso (cokernelComparison a (twistedPencilSections f L j)) := by
  obtain ⟨N, surj⟩ := eventually_shortExact_twistedPencilSections f L amp
    (Stacks.CommutingFamily.shortExact_kernel_ι_factorThruImage a)
    (Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel hA hB a)
  obtain ⟨M, im⟩ := eventually_shortExact_twistedPencilSections f L amp
    (Stacks.CommutingFamily.shortExact_image_ι_cokernel_π a)
    (Stacks.AlgebraicGeometry.ProperMapping.isCoherent_image hA hB a)
  refine ⟨max N M, fun j hj ↦ ?_⟩
  let F := twistedPencilSections f L j
  have h₁ : Epi (F.map (Abelian.factorThruImage a)) := (surj j ((le_max_left _ _).trans hj)).epi_g
  have h₂ := im j ((le_max_right _ _).trans hj)
  let T := (ShortComplex.cokernelSequence a).map F
  let U := (ShortComplex.mk (Abelian.image.ι a) (cokernel.π a) (kernel.condition _)).map F
  let φ : T ⟶ U :=
    { τ₁ := F.map (Abelian.factorThruImage a), τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by change F.map _ ≫ F.map _ = _ ≫ 𝟙 _; rw [Category.comp_id, ← F.map_comp, Abelian.image.fac]; rfl
      comm₂₃ := by simp [T, U] }
  have hT : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h₂.exact
  have : Epi T.g := h₂.epi_g
  let e := (cokernelIsCokernel (F.map a)).coconePointUniqueUpToIso hT.gIsCokernel
  have h : e.hom = cokernelComparison a F := by
    apply (cancel_epi (cokernel.π _)).mp
    rw [π_comp_cokernelComparison]
    exact (cokernelIsCokernel (F.map a)).comp_coconePointUniqueUpToIso_hom hT.gIsCokernel WalkingParallelPair.one
  change IsIso (cokernelComparison a F)
  rw [← h]
  infer_instance

/-- For the zero scheme of any section, even a zero divisor, the cokernel
of the map on high twisted sections is the module of twisted sections of
the pushforward of the restriction. The identification respects restriction. -/
theorem eventually_twistedSections_zeroScheme [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D] (s : D.sections) :
    let a := D.unitHomEquiv.symm s
    let i := (AlgebraicGeometry.zeroScheme X D (s.eval (Opposite.op ⊤))).subschemeι
    let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app D
    ∃ N : ℕ, ∀ j ≥ N, let F := twistedPencilSections f L j
      ∃ e : cokernel (F.map a) ≅ F.obj ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj D)),
        cokernel.π (F.map a) ≫ e.hom = F.map η := by
  dsimp only
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property D :=
    ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D›
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme X D s
  obtain ⟨N, hN⟩ := eventually_isIso_twistedSections_cokernel f L amp (D.unitHomEquiv.symm s)
    (Stacks.AlgebraicGeometry.CoherentKernel.structureSheaf_isCoherent X)
    (Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible (X := X) D)
  refine ⟨N, fun j hj ↦ ?_⟩
  let F := twistedPencilSections f L j
  have := hN j hj
  refine ⟨asIso (cokernelComparison _ F) ≪≫ F.mapIso e, ?_⟩
  change cokernel.π _ ≫ cokernelComparison _ F ≫ F.map e.hom = _
  rw [← Category.assoc, π_comp_cokernelComparison, ← F.map_comp, he]

/-- On the source of i, tensor D with the pullback of the j-th power of L. -/
def restrictedPencilTwist {Y : Scheme.{0}} (i : Y ⟶ X) (D : Y.Modules) (j : ℕ) : Y.Modules :=
  Stacks.RelativeVeryAmple.tensorModules Y D
    ((Scheme.Modules.pullback i).obj (tensorPowModule X L (j : ℤ)))

/-- Twisted sections of a direct image are the sections on its source twisted
by the pulled-back power, with the same action of the affine base. -/
def twistedSections_pushforwardEquiv {Y : Scheme.{0}} (i : Y ⟶ X) (D : Y.Modules) (j : ℕ) :
    let T := restrictedPencilTwist L i D j
    letI := Module.compHom Γ(T, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
    (twistedPencilSections f L j).obj ((Scheme.Modules.pushforward i).obj D) ≃ₗ[R] Γ(T, ⊤) := by
  let M := tensorPowModule X L (j : ℤ)
  have invM : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    isInvertibleModule_tensorPowModule X L _
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invM
  let T := restrictedPencilTwist L i D j
  let e : (twistFunctor L (j : ℤ)).obj ((Scheme.Modules.pushforward i).obj D) ≅
      (Scheme.Modules.pushforward i).obj T :=
    Stacks.ProjectionFormula.projectionFormulaIso i.toLRSHom.toShHom D M
  let V := moduleGlobalSections X ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let _ := Module.compHom Γ(T, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
  let e' : V.obj ((Scheme.Modules.pushforward i).obj T) ≃ₗ[R] Γ(T, ⊤) := by
    refine { AddEquiv.refl _ with map_smul' := fun r x ↦ ?_ }
    have hr : i.appTop.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
        (i ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    let z : Γ(T, ⊤) := x
    exact congrArg (fun a : Γ(Y, ⊤) ↦ (a • z : Γ(T, ⊤))) hr
  exact (V.mapIso e).toLinearEquiv.trans e'

/-- In large degrees the cokernel on sections computes the sections on the
zero scheme itself after twisting, over the original affine base. -/
theorem eventually_cokernel_equiv_zeroSchemeSections [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D] (s : D.sections) :
    let i := (AlgebraicGeometry.zeroScheme X D (s.eval (Opposite.op ⊤))).subschemeι
    ∃ N : ℕ, ∀ j ≥ N,
      let T := restrictedPencilTwist L i ((Scheme.Modules.pullback i).obj D) j
      letI := Module.compHom Γ(T, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
      Nonempty ((cokernel ((twistedPencilSections f L j).map (D.unitHomEquiv.symm s)) : ModuleCat R) ≃ₗ[R] Γ(T, ⊤)) := by
  obtain ⟨N, hN⟩ := eventually_twistedSections_zeroScheme f L amp D s
  refine ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨e, _⟩ := hN j hj
  exact ⟨e.toLinearEquiv.trans (twistedSections_pushforwardEquiv f L _ _ j)⟩

local instance sectionRingCommutative (Y : Scheme.{0}) :
    ∀ U, IsMulCommutative (Y.ringCatSheaf.obj.obj U) :=
  fun U ↦ inferInstanceAs (IsMulCommutative (Y.presheaf.obj U))

/-- Multiplication by a scalar of the affine base, viewed as a section of
the structure module. -/
def pencilBaseScalarSection (r : R) : (SheafOfModules.unit X.ringCatSheaf).sections :=
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
    ((Stacks.SheafOfModules.terminalSectionToEnd X.ringCatSheaf ⊤ isTerminalTop c).asHom.app _)

theorem pencilBaseScalarSection_eval (r : R) :
    (pencilBaseScalarSection f r).eval (.op ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r := by
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r
  change X.presheaf.map (𝟙 _) c * 1 = c
  simp

/-- On each twisted global section module the section morphism of r is
multiplication by the original base scalar r. -/
theorem twistedPencilSections_baseScalar (r : R) (j : ℕ) :
    let O := SheafOfModules.unit X.ringCatSheaf
    let F := twistedPencilSections f L j
    F.map (O.unitHomEquiv.symm (pencilBaseScalarSection f r)) =
      ModuleCat.ofHom (LinearMap.lsmul R (F.obj O) r) := by
  dsimp only
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r
  let a := Stacks.SheafOfModules.terminalSection X.ringCatSheaf ⊤ isTerminalTop c
  let O := SheafOfModules.unit X.ringCatSheaf
  let B := tensorPowModule X L (j : ℤ)
  let T := twistFunctor L (j : ℤ)
  let : ∀ U, IsMulCommutative ((Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U) :=
    fun U ↦ inferInstanceAs (IsMulCommutative (X.presheaf.obj U))
  have h : T.map ((Stacks.SheafOfModules.globalSectionToEnd X.ringCatSheaf a).asHom.app O) =
      (Stacks.SheafOfModules.globalSectionToEnd X.ringCatSheaf a).asHom.app (T.obj O) :=
    AlgebraicGeometry.SheafOfModules.sheafTensorRight_map_globalSectionToEnd X.sheaf B a O
  rw [pencilBaseScalarSection, Equiv.symm_apply_apply]
  ext x
  let z : Γ(T.obj O, ⊤) := x
  refine (congrArg (fun u : T.obj O ⟶ T.obj O ↦ (u.val.app (.op ⊤)).hom z) h).trans ?_
  change (X.presheaf.map (𝟙 _) c) • z = c • z
  simp

private def quotientEquivScalarCokernel (V : ModuleCat R) (r : R) :
    (V ⧸ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R V)) ≃ₗ[R]
      (cokernel (ModuleCat.ofHom (LinearMap.lsmul R V r)) : ModuleCat R) := by
  let a : V ⟶ V := ModuleCat.ofHom (LinearMap.lsmul R V r)
  have hr : a.hom.range = (Ideal.span {r} : Ideal R) • (⊤ : Submodule R V) := by
    rw [Submodule.ideal_span_singleton_smul]
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range, a]
  exact (Submodule.quotEquivOfEq _ _ hr.symm).trans (ModuleCat.cokernelIsoRangeQuotient a).symm.toLinearEquiv

/-- For a principal closed subscheme on a proper polarized scheme, dividing
high twisted sections by the base scalar computes the twisted sections on its
zero scheme. The scalar is allowed to be a zero divisor. -/
theorem eventually_quotient_equiv_principalSections [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) (r : R)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (SheafOfModules.unit X.ringCatSheaf)] :
    let O := SheafOfModules.unit X.ringCatSheaf
    let i := (AlgebraicGeometry.zeroScheme X O (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r)).subschemeι
    ∃ N : ℕ, ∀ j ≥ N,
      let M := (twistedPencilSections f L j).obj O
      let T := restrictedPencilTwist L i ((Scheme.Modules.pullback i).obj O) j
      letI := Module.compHom Γ(T, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
      Nonempty ((M ⧸ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R M)) ≃ₗ[R] Γ(T, ⊤)) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  obtain ⟨N, hN⟩ := eventually_cokernel_equiv_zeroSchemeSections f L amp O (pencilBaseScalarSection f r)
  rw [pencilBaseScalarSection_eval] at hN
  refine ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨e⟩ := hN j hj
  rw [twistedPencilSections_baseScalar] at e
  exact ⟨(quotientEquivScalarCokernel ((twistedPencilSections f L j).obj O) r).trans e⟩

/-- Dividing the ordinary global sections of a large power of L by a principal
base ideal gives the sections of the same power restricted to its zero scheme. -/
theorem eventually_quotient_equiv_principalPower [IsNoetherianRing R] [IsProper f]
    (amp : IsAmple X L) (r : R)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (SheafOfModules.unit X.ringCatSheaf)] :
    let O := SheafOfModules.unit X.ringCatSheaf
    let i := (AlgebraicGeometry.zeroScheme X O (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r)).subschemeι
    ∃ N : ℕ, ∀ j ≥ N,
      let B := tensorPowModule X L (j : ℤ)
      let D := (Scheme.Modules.pullback i).obj B
      letI := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
      letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
      Nonempty ((Γ(B, ⊤) ⧸ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R Γ(B, ⊤))) ≃ₗ[R] Γ(D, ⊤)) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let i := (AlgebraicGeometry.zeroScheme X O (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r)).subschemeι
  obtain ⟨N, hN⟩ := eventually_quotient_equiv_principalSections f L amp r
  refine ⟨N, fun j hj ↦ ?_⟩
  let B := tensorPowModule X L (j : ℤ)
  let Y := (AlgebraicGeometry.zeroScheme X O (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r)).subscheme
  let D := (Scheme.Modules.pullback i).obj B
  let U := moduleGlobalSections X ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let V := moduleGlobalSections Y ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop).hom
  let a := (U.mapIso (AlgebraicGeometry.SheafOfModules.sheafTensorRightUnitIso X.sheaf B)).symm.toLinearEquiv
  let I : Ideal R := Ideal.span {r}
  let b := Submodule.Quotient.equiv (I • ⊤) (I • ⊤) a (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])
  have : (SheafOfModules.pushforward i.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).isRightAdjoint
  let p : (Scheme.Modules.pullback i).obj O ≅ SheafOfModules.unit Y.ringCatSheaf :=
    @asIso _ _ _ _ _ (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal.{0} i.toRingCatSheafHom)
  let e : restrictedPencilTwist L i ((Scheme.Modules.pullback i).obj O) j ≅ D :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Y p (Iso.refl D) ≪≫
      AlgebraicGeometry.SheafOfModules.sheafTensorRightUnitIso Y.sheaf D
  obtain ⟨h⟩ := hN j hj
  exact ⟨b.trans (h.trans (V.mapIso e).toLinearEquiv)⟩

end DimensionGrowth.Katz
