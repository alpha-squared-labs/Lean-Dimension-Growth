/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerGeometricFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticTrace
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMap
import Mathlib.GroupTheory.Perm.Sign

/-! The sign of the permutation of a finite étale fibre gives the
quadratic character of the square-root cover of an invertible function. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Sign
variable {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X) (Y : FiniteEtaleOver X)
local notation "F" => finiteEtaleFiberFunctor x
local instance finiteFibre (x : GeometricPoint X) (Y : FiniteEtaleOver X) :
    Fintype ((finiteEtaleFiberFunctor x).obj Y) := by
  let := finite_finiteEtaleFiber x Y
  exact Fintype.ofFinite _

def etalePermutationSign : EtaleFundamentalGroup X x →* ℤˣ :=
  Equiv.Perm.sign.comp ((Pi.evalMonoidHom _ Y).comp (componentEmbedding (F)))

theorem etalePermutationSign_continuous {T : Type*} [TopologicalSpace T] (g : ℤˣ → T) :
    Continuous (fun s ↦ g (etalePermutationSign x Y s)) := by
  let (Z : FiniteEtaleOver X) : TopologicalSpace ((F).obj Z) := ⊥
  let (Z : FiniteEtaleOver X) : DiscreteTopology ((F).obj Z) := ⟨rfl⟩
  let (Z : FiniteEtaleOver X) : TopologicalSpace (Equiv.Perm ((F).obj Z)) := autTopology
  let : T2Space (Equiv.Perm ((F).obj Y)) :=
    (⟨Topology.IsInducing.induced _, Equiv.coe_fn_injective⟩ :
      Topology.IsEmbedding (fun e : Equiv.Perm ((F).obj Y) ↦ (e : (F).obj Y → (F).obj Y))).t2Space
  have h1 : Continuous fun s : EtaleFundamentalGroup X x ↦ componentEmbedding (F) s := continuous_induced_dom
  have h2 := (continuous_apply Y).comp h1
  exact (continuous_of_discreteTopology (f := fun p : Equiv.Perm ((F).obj Y) ↦ g (Equiv.Perm.sign p))).comp h2

theorem etalePermutationSign_path {z : GeometricPoint X} (e : finiteEtaleFiberFunctor z ≅ (F))
    (s : EtaleFundamentalGroup X z) :
    etalePermutationSign x Y (etaleFundamentalGroupMulEquiv e s) = etalePermutationSign z Y s := by
  symm
  apply Equiv.Perm.sign_eq_sign_of_equiv _ _ ((e.app Y).toEquiv)
  intro v
  exact (etaleFundamentalGroupMulEquiv_app_apply e s Y v).symm
end Sign

open KummerSign
variable {A : Type} [CommRing A] [Nontrivial A] (u : A) (hu : IsUnit u) (two : IsUnit (2:A))


def squareRootEtaleCover : FiniteEtaleOver (Spec (CommRingCat.of A)) := by
  let b := (cover_finiteEtale u hu two).2.some
  let fin : Module.Finite A (Cover u) := Module.Finite.of_basis b
  let et : Algebra.Etale A (Cover u) := (cover_finiteEtale u hu two).1
  exact MorphismProperty.Over.mk ⊤ (Spec.algebraMap A (Cover u))
    ⟨by rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.mpr fin,
     (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr et)⟩

variable (x : GeometricPoint (Spec (CommRingCat.of A)))

def squareRootFibreEquiv :
    (finiteEtaleFiberFunctor x).obj (squareRootEtaleCover u hu two) ≃ {z : x.residueField // z^2 = (Spec.preimage x.hom).hom u} := by
  let e : (finiteEtaleFiberFunctor x).obj (squareRootEtaleCover u hu two) ≃
      {g : Cover u →+* x.residueField // g.comp (AdjoinRoot.of (equation u)) = (Spec.preimage x.hom).hom} := {
    toFun := fun s ↦ ⟨(Spec.preimage s.val).hom, by
      have h : CommRingCat.ofHom (algebraMap A (Cover u)) ≫ Spec.preimage s.val = Spec.preimage x.hom := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
        exact s.property
      exact congrArg CommRingCat.Hom.hom h⟩
    invFun := fun s ↦ ⟨Spec.map (CommRingCat.ofHom s.val), by
      change Spec.map (CommRingCat.ofHom s.val) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Cover u))) = x.hom
      rw [← Spec.map_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext s.property)).trans (Spec.map_preimage _)⟩
    left_inv := fun s ↦ Subtype.ext (Spec.map_preimage _)
    right_inv := fun s ↦ Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom s.val))) }
  exact e.trans (rootEquiv u (Spec.preimage x.hom).hom)

variable [ConnectedSpace (Spec (CommRingCat.of A))]
def squareRootSign := etalePermutationSign x (squareRootEtaleCover u hu two)

/-- For two nonzero roots a scalar involution is the identity or the
transposition, so the integer sign of its permutation equals its scalar. -/
private theorem sign_of_two_roots {T Ω : Type} [Fintype T] [Field Ω] [IsAlgClosed Ω]
    {z : Ω} (nz : z ≠ 0) (odd : (2:Ω) ≠ 0) (e : T ≃ {v : Ω // v^2 = z})
    (g : Equiv.Perm T) (a : ℤ) (unit : a = 1 ∨ a = -1)
    (act : ∀ t, (e (g t) : Ω) = (a:Ω) * (e t : Ω)) : (Equiv.Perm.sign g : ℤ) = a := by
  rcases unit with rfl | rfl
  · have id : g = 1 := by
      ext t
      exact e.injective (Subtype.ext (by simpa using act t))
    simp [id]
  · obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    let v := e.symm ⟨r,hr⟩
    let w := e.symm ⟨-r, by simpa only [neg_sq] using hr⟩
    have nv : (e v : Ω) = r := congrArg Subtype.val (e.apply_symm_apply _)
    have nw : (e w : Ω) = -r := congrArg Subtype.val (e.apply_symm_apply _)
    have ne : v ≠ w := by
      intro h
      have h' : r = -r := nv.symm.trans (h ▸ nw)
      have rz : r = 0 := (mul_eq_zero.mp (show (2:Ω)*r = 0 by linear_combination h')).resolve_left odd
      exact nz (by simp [← hr,rz])
    have all (t : T) : t = v ∨ t = w := by
      have sq := (e t).property.trans hr.symm
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).imp (fun h ↦ e.injective (Subtype.ext (h.trans nv.symm)))
        (fun h ↦ e.injective (Subtype.ext (h.trans nw.symm)))
    have sw : g = Equiv.swap v w := by
      ext t
      rcases all t with rfl | rfl
      · rw [Equiv.swap_apply_left]
        apply e.injective
        apply Subtype.ext
        rw [nw]
        simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,nv,nw] using act v
      · rw [Equiv.swap_apply_right]
        apply e.injective
        apply Subtype.ext
        rw [nv]
        simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,nv,nw,neg_neg] using act w
    simp [sw,Equiv.Perm.sign_swap ne]

theorem squareRootSign_closedPoint (y : closedPoints (Spec (.of A))) (c : FrobeniusData x y) :
    letI := c.finite_residueField
    letI := Fintype.ofFinite ((Spec (.of A)).residueField y.val)
    (squareRootSign u hu two x c.element⁻¹ : ℤ) = quadraticChar _ (affineResidueEval y.val u) := by
  let L : Type := (Spec (.of A)).residueField y.val
  let : Finite L := c.finite_residueField
  let : Fintype L := Fintype.ofFinite _
  let φ := affineResidueEval y.val
  let z := c.geometricPoint
  let e := squareRootFibreEquiv u hu two z
  let Y := squareRootEtaleCover u hu two
  let g := (c.localElement.asIso.app Y).toEquiv
  let a := quadraticChar L (φ u)
  have nzL : φ u ≠ 0 := (hu.map φ).ne_zero
  have oddL : ringChar L ≠ 2 := by
    intro bad
    have ch : CharP L 2 := bad ▸ ringChar.charP L
    apply (two.map φ).ne_zero
    rw [map_ofNat]
    exact CharP.cast_eq_zero L 2
  have eval : (Spec.preimage z.hom).hom = (algebraMap L c.closure).comp φ := by
    apply CommRingCat.hom_ext_iff.mp
    apply Spec.map_injective
    rw [Spec.map_preimage]
    exact (congrArg (Spec.map (CommRingCat.ofHom (algebraMap L c.closure)) ≫ ·)
      (Spec.map_preimage ((Spec (.of A)).fromSpecResidueField y.val)).symm).trans
      ((Spec.map_comp _ _).symm)
  have two' : (2:c.closure) ≠ 0 := by simpa only [map_ofNat] using (two.map (Spec.preimage z.hom).hom).ne_zero
  have nz : (Spec.preimage z.hom).hom u ≠ 0 := (hu.map _).ne_zero
  have act (t : (finiteEtaleFiberFunctor z).obj Y) : (e (g t)).val = (a:z.residueField) * (e t).val := by
    have maps : Spec.preimage (g t).val =
        Spec.preimage t.val ≫ CommRingCat.ofHom c.frobenius.toRingEquiv.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
      exact c.localElement_app_apply _ t
    have moved := congrArg (fun h ↦ CommRingCat.Hom.hom h (AdjoinRoot.root (equation u))) maps
    change (e (g t)).val = c.frobenius (e t).val at moved
    rw [moved]
    let q := Fintype.card L
    have oq := FiniteField.odd_card_of_char_ne_two oddL
    have qeq : q = 2*(q/2)+1 := by dsimp [q]; omega
    have val := congrArg (algebraMap L c.closure) (quadraticChar_eq_pow_of_char_ne_two' oddL (φ u))
    rw [map_intCast,map_pow] at val
    have rt : (e t).val^2 = algebraMap L c.closure (φ u) := (e t).property.trans (DFunLike.congr_fun eval u)
    change (e t).val^q = _
    conv_lhs => rw [qeq,pow_succ,pow_mul,rt,← val]
  rw [map_inv,Int.units_inv_eq_self]
  change (etalePermutationSign x Y (etaleFundamentalGroupMulEquiv c.path c.localElement) : ℤ) = a
  rw [etalePermutationSign_path]
  let := finiteFibre z Y
  exact sign_of_two_roots nz two' e g a (sq_eq_one_iff.mp (quadraticChar_sq_one nzL)) act

end DimensionGrowth.BettiPhaseGraph
