/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinaryFieldExtension
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierComplementExtVanishing
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothSupportPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePuritySupport
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteDescent.PullbackConservative

/-! Descent of the vanishing range of smooth-pair purity (SGA 4 XVI 3.7)
from an algebraic closure. Only ordinary direct images of the open
complement are transported across the field extension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] (N : ℕ) [NeZero N] (unit : IsUnit (N : k))
    {X Z U : Scheme.{0}} (p : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (ZMod N) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (ZMod N) f
local notation "E" T:arg => unitSheaf (X := T) N
variable (e₀ : (etaleModuleDirectImage.{0,0} (ZMod N) j).obj (unitSheaf (X := U) N) ≅
      unitSheaf (X := X) N) (e c : ℕ)
    [SmoothOfRelativeDimension (e+c) p] [SmoothOfRelativeDimension e (i ≫ p)]

include e₀ comp unit p e in
private theorem geometric_complement_vanishing [IsAlgClosed k] [CompactSpace Z]
    (q : ℕ) (pos : 0 < q) (below : q+1 < 2*c) :
    IsZero (((D j).rightDerived q).obj (E U)) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    let H := ((D j).rightDerived (n+1)).obj (E U)
    let B := (I i).obj H
    have u := unit.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
    have := Purity.isIso_unit_rightDerived_directImage_of_isOpenImmersion (Nat.pos_of_ne_zero (NeZero.ne N))
      (by simpa only [map_natCast,Int.cast_natCast] using u) j i comp (E U) (n+1) pos
    let η := asIso ((etaleModuleInverseImageAdj.{0,0} (ZMod N) i).unit.app H)
    obtain ⟨_,bij⟩ := exists_higherBoundaryTransgression N i j comp (E U) (E X) e₀ n
      (fun b hb le ↦ ih b (by omega) hb (by omega))
    have := smoothClosed_ext_unit_below_codimension k p N unit i e c B (n+2) below
    have homUnique : Subsingleton ((D i).obj B ⟶ H) := (bij B).1.subsingleton
    apply (IsZero.iff_id_eq_zero H).mpr
    calc
      𝟙 H = η.hom ≫ η.inv := η.hom_inv_id.symm
      _ = η.hom ≫ 0 := congrArg (η.hom ≫ ·) (homUnique.elim η.inv 0)
      _ = 0 := comp_zero

private theorem component_range {A B C T : Scheme.{0}} {a : A ⟶ B} {b : A ⟶ C}
    {f : B ⟶ T} {g : C ⟶ T} (sq : IsPullback a b f g) : Set.range a.base = f.base ⁻¹' Set.range g.base := by
  have onto : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
  rw [← Scheme.Pullback.range_fst f g,← sq.isoPullback_hom_fst,Scheme.Hom.comp_base,TopCat.coe_comp,
    Set.range_comp,Set.range_eq_univ.mpr onto,Set.image_univ]

private def pullUnit {A B : Scheme.{0}} (v : A ⟶ B) : (I v).obj (E B) ≅ E A :=
  (etaleModuleInverseImageConstantIso.{0,0} (ZMod N) v).app (ModuleCat.of (ZMod N) (ULift.{1} (ZMod N)))

include comp e₀ unit p e in
/-- Ordinary direct images of the constant cyclic sheaf across a smooth
boundary vanish in positive degrees q < 2c−1 over the original field,
assuming just the degree-zero extension across the boundary. -/
theorem arithmeticSmoothBoundary_images_isZero [CompactSpace Z] (q : ℕ) (pos : 0 < q) (below : q+1 < 2*c) :
    IsZero (((D j).rightDerived q).obj (E U)) := by
  let L := AlgebraicClosure k
  let t := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let x := pullback.snd t p
  let u := pullback.snd t (j ≫ p)
  let p' := pullback.fst t p
  let j' := FieldExtensionBaseChange.baseChangeMap t p (j ≫ p) j rfl
  let i' := FieldExtensionBaseChange.baseChangeMap t p (i ≫ p) i rfl
  let js := FieldExtensionBaseChange.isPullback_baseChangeMap t p (j ≫ p) j rfl
  let isq := FieldExtensionBaseChange.isPullback_baseChangeMap t p (i ≫ p) i rfl
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback js.flip inferInstance
  have : QuasiCompact j' := MorphismProperty.of_isPullback js.flip inferInstance
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback isq.flip inferInstance
  have : QuasiCompact (i ≫ p) := quasiCompact_of_compactSpace (i ≫ p)
  have : QuasiCompact (pullback.fst t (i ≫ p)) := MorphismProperty.pullback_fst t (i ≫ p) inferInstance
  have : CompactSpace (pullback t (i ≫ p)).carrier := QuasiCompact.compactSpace_of_compactSpace (pullback.fst t (i ≫ p))
  have : SmoothOfRelativeDimension (e+c) p' := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_hasPullback t p).flip inferInstance
  have : SmoothOfRelativeDimension e (i' ≫ p') := by
    rw [show i' ≫ p' = pullback.fst t (i ≫ p) from FieldExtensionBaseChange.baseChangeMap_fst ..]
    exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback t (i ≫ p)).flip inferInstance
  have compl' : Set.range j'.base = (Set.range i'.base)ᶜ := by
    rw [component_range js,component_range isq,comp,Set.preimage_compl]
  have : QuasiSeparated j := AlgebraicGeometry.IsSeparated.instQuasiSeparated j
  let bc (r : ℕ) := ordinaryImage_fieldExtensionIso k L N unit p j (E U) r ≪≫
    ((D j').rightDerived r).mapIso (pullUnit N u)
  let zeroIso : (D j').obj (E (pullback t (j ≫ p))) ≅ E (pullback t p) :=
    ((D j').rightDerivedZeroIsoSelf.app _).symm ≪≫ (bc 0).symm ≪≫
      (I x).mapIso ((D j).rightDerivedZeroIsoSelf.app _ ≪≫ e₀) ≪≫ pullUnit N x
  have unit' : IsUnit (N : L) := by simpa only [map_natCast] using unit.map (algebraMap k L)
  have vanish := (geometric_complement_vanishing L N unit' p' i' j' compl' zeroIso e c q pos below).of_iso (bc q)
  have : Surjective t := ⟨fun _ ↦ ⟨default,Subsingleton.elim _ _⟩⟩
  have : Surjective x := MorphismProperty.pullback_snd t p ‹Surjective t›
  let H := ((D j).rightDerived q).obj (E U)
  let F := etaleModuleForgetAb.{0,0} (ZMod N) X
  have z : IsZero (F.obj H) := isZero_of_isZero_smallEtalePullbackAb x <|
    ((etaleModuleForgetAb.{0,0} (ZMod N) _).map_isZero vanish).of_iso
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage x).app _ ≪≫ (etaleModuleForgetInverseImageIso.{0,0} (ZMod N) x).app H)
  exact (IsZero.iff_id_eq_zero _).mpr (F.map_injective (z.eq_of_src _ _))

include unit comp e₀ p e in
/-- Vanishing half of smooth-pair purity with arbitrary boundary source
and invertible cyclic coefficients on the arithmetic base. -/
theorem arithmeticSmoothClosed_ext_unit_of_complement [CompactSpace Z]
    (G : EtaleModules.{0,0} (ZMod N) Z) (q : ℕ) (lt : q < 2*c) :
    Subsingleton (Ext.{1} ((D i).obj G) (E X) q) :=
  Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target e₀ q
    (closedSupport_ext_of_complement_images N i j comp (E U) G q (fun b pos small ↦
      arithmeticSmoothBoundary_images_isZero k N unit p i j comp e₀ e c b pos (by omega)))

end DimensionGrowth.Fourier
