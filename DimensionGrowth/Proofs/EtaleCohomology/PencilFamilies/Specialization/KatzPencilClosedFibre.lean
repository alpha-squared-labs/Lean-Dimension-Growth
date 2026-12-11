/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilFamily
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSectionSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization
import Mathlib.RingTheory.Polynomial.Ideal

/-! The closed fibre at t as the zero scheme of the base scalar T − t. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k]
local notation "P" => Spec (CommRingCat.of (Polynomial k))

/-- The structure module is an invertible sheaf. -/
theorem pencilUnitInvertible (Y : Scheme.{0}) :
    AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
      (SheafOfModules.unit Y.ringCatSheaf) :=
  Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (Stacks.SheafOfModules.isInvertible_unit _ _)

/-- The evaluation point is cut out scheme-theoretically by T − t on the affine line. -/
theorem pencilParameter_ideal (t : k) :
    @AlgebraicGeometry.zeroScheme (P) (SheafOfModules.unit (P).ringCatSheaf) (pencilUnitInvertible _)
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.X - Polynomial.C t)) =
    (pencilParameter t).ker := by
  let a := CommRingCat.ofHom (Polynomial.evalRingHom t)
  let E := Scheme.ΓSpecIso (.of (Polynomial k))
  let D := Scheme.ΓSpecIso (.of k)
  have hc : QuasiCompact (pencilParameter t) := inferInstanceAs (QuasiCompact (Spec.map a))
  have := pencilUnitInvertible (P)
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, AlgebraicGeometry.zeroScheme_ideal_of_trivialization _ _ _ _ (LinearEquiv.refl _ _)
    (E.inv.hom (Polynomial.X - Polynomial.C t)) (by change (P).presheaf.map (𝟙 _) _ = _; simp [E])]
  change Ideal.span {E.inv.hom (Polynomial.X - Polynomial.C t)} = RingHom.ker (Spec.map a).appTop.hom
  rw [← Set.image_singleton, ← Ideal.map_span, ← Polynomial.ker_evalRingHom]
  change (RingHom.ker a.hom).map E.commRingCatIsoToRingEquiv.symm.toRingHom = _
  have h : E.hom ≫ a = (Spec.map a).appTop ≫ D.hom := (Scheme.ΓSpecIso_naturality a).symm
  calc
    _ = (RingHom.ker a.hom).comap E.commRingCatIsoToRingEquiv := Ideal.map_symm _
    _ = RingHom.ker (E.hom ≫ a).hom := RingHom.comap_ker _ _
    _ = RingHom.ker ((Spec.map a).appTop ≫ D.hom).hom := congrArg (fun g ↦ RingHom.ker (CommRingCat.Hom.hom g)) h
    _ = _ := RingHom.ker_comp_of_injective _ D.commRingCatIsoToRingEquiv.injective

/-- Over any scheme above the parameter line, the fibre closed immersion is
cut out by the pullback of the section T − t. -/
private theorem pencilParameter_fibreIdeal {Y : Scheme.{0}} (q : Y ⟶ (P)) (t : k) :
    let O := SheafOfModules.unit (P).ringCatSheaf
    letI := pencilUnitInvertible (P)
    let σ := (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.X - Polynomial.C t)
    AlgebraicGeometry.zeroScheme Y ((Scheme.Modules.pullback q).obj O) (pullbackGlobalSections q O σ) =
      (pullback.fst q (pencilParameter t)).ker := by
  dsimp only
  have : IsClosedImmersion (pencilParameter t) := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Polynomial.evalRingHom t)) (fun x ↦ ⟨Polynomial.C x, Polynomial.eval_C⟩)
  have := pencilUnitInvertible (P)
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← pencilParameter_ideal]
  exact Stacks.Divisors.zeroScheme_pullback q (SheafOfModules.unit (P).ringCatSheaf) _

/-- The equation of the closed fibre as an ordinary global function on the total
space, even if q is not flat. -/
theorem pencilParameter_principalFibre {Y : Scheme.{0}} (q : Y ⟶ (P)) (t : k) :
    @AlgebraicGeometry.zeroScheme Y (SheafOfModules.unit Y.ringCatSheaf) (pencilUnitInvertible Y)
      (q.appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.X - Polynomial.C t))) =
      (pullback.fst q (pencilParameter t)).ker := by
  let O := SheafOfModules.unit (P).ringCatSheaf
  have := pencilUnitInvertible (P)
  have := pencilUnitInvertible Y
  let σ := (Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.X - Polynomial.C t)
  have : (SheafOfModules.pushforward q.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction q).isRightAdjoint
  let e : (Scheme.Modules.pullback q).obj O ≅ SheafOfModules.unit Y.ringCatSheaf :=
    @asIso _ _ _ _ _ (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal.{0} q.toRingCatSheafHom)
  refine (AlgebraicGeometry.zeroScheme_eq_of_iso (X := Y) (s := pullbackGlobalSections q O σ) e ?_).symm.trans
    (pencilParameter_fibreIdeal q t)
  exact Stacks.Divisors.pullbackGlobalSections_unit_appTop q σ

/-- The canonical map identifies the actual fibre with the zero subscheme
over the original total space. -/
theorem pencilParameter_fibreIso {Y : Scheme.{0}} (q : Y ⟶ (P)) (t : k) :
    let Z := @AlgebraicGeometry.zeroScheme Y (SheafOfModules.unit Y.ringCatSheaf) (pencilUnitInvertible Y)
      (q.appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom (Polynomial.X - Polynomial.C t)))
    ∃ e : pullback q (pencilParameter t) ≅ Z.subscheme, e.hom ≫ Z.subschemeι = pullback.fst _ _ := by
  dsimp only
  rw [pencilParameter_principalFibre]
  have : IsClosedImmersion (pencilParameter t) := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Polynomial.evalRingHom t)) (fun x ↦ ⟨Polynomial.C x, Polynomial.eval_C⟩)
  exact ⟨asIso (pullback.fst q (pencilParameter t)).toImage, Scheme.Hom.toImage_imageι _⟩

/-- In high degrees the module fibre rank at an evaluation point is the
dimension of the actual closed fibre's twisted sections. -/
theorem eventually_sectionFibreRank_closed {Y : Scheme.{0}} (q : Y ⟶ (P)) [IsProper q]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (amp : Stacks.Ample.IsAmple Y L)
    (t : k) (I : Ideal (Polynomial k)) [I.IsMaximal] (hI : I = RingHom.ker (Polynomial.evalRingHom t)) :
    let r := Polynomial.X - Polynomial.C t
    let i := (@AlgebraicGeometry.zeroScheme Y (SheafOfModules.unit Y.ringCatSheaf) (pencilUnitInvertible Y)
      (((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom r)).subschemeι
    ∃ N : ℕ, ∀ j ≥ N,
      let D := (Scheme.Modules.pullback i).obj (Stacks.Ample.tensorPowModule Y L (j : ℤ))
      letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ (i ≫ q).appTop).hom
      letI := Module.compHom Γ(D, ⊤) (algebraMap k (Polynomial k))
      sectionFibreRank q L j I = Module.finrank k Γ(D, ⊤) := by
  let r := Polynomial.X - Polynomial.C t
  let O := SheafOfModules.unit Y.ringCatSheaf
  have := pencilUnitInvertible Y
  let i := (AlgebraicGeometry.zeroScheme Y O (((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom r)).subschemeι
  obtain ⟨N, hN⟩ := eventually_quotient_equiv_principalPower q L amp r
  refine ⟨N, fun j hj ↦ ?_⟩
  let B := Stacks.Ample.tensorPowModule Y L (j : ℤ)
  let D := (Scheme.Modules.pullback i).obj B
  let _ := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom
  let _ := Module.compHom Γ(B, ⊤) (algebraMap k (Polynomial k))
  let _ := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ (i ≫ q).appTop).hom
  let _ := Module.compHom Γ(D, ⊤) (algebraMap k (Polynomial k))
  have := IsScalarTower.of_compHom k (Polynomial k) Γ(B, ⊤)
  have := IsScalarTower.of_compHom k (Polynomial k) Γ(D, ⊤)
  have hr := finrank_fibre_eq_quotient_at Γ(B, ⊤) t I hI
  have hi : I = Ideal.span {r} := hI.trans (Polynomial.ker_evalRingHom t)
  obtain ⟨e⟩ := hN j hj
  rw [sectionFibreRank_eq_power]
  change Module.finrank I.ResidueField (I.Fiber Γ(B, ⊤)) = Module.finrank k Γ(D, ⊤)
  rw [hr]
  rw [hi]
  exact (e.restrictScalars k).finrank_eq

end DimensionGrowth.Katz
