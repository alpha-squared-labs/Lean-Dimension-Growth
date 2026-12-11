/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilOrdinaryDualSections
public import Mathlib.Algebra.Module.TransferInstance

/-! A compatible family of ordinary dual sections is a family of sheaf
morphisms whose squares commute with the actual torsion and coefficient
transitions on the parameter scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom

variable {S : Scheme.{0}} {R T Ω : Type} [CommRing R] [CommRing T] [Field Ω] [IsSepClosed Ω]
  (h : R →+* T) (p : Spec (.of Ω) ⟶ S)
local notation "J" => Scheme.smallEtaleTopology S
local notation "Φ" => Scheme.pointSmallEtale p
set_option quotPrecheck false in
local notation "res" => ModuleCat.restrictScalars.{0} h
local notation "NR" => ModuleCat.of R R
local notation "NT" => ModuleCat.of T T
set_option quotPrecheck false in
local notation "CR" => Functor.obj (constantSheaf J (ModuleCat.{0} R)) NR
set_option quotPrecheck false in
local notation "CT" => Functor.obj (constantSheaf J (ModuleCat.{0} T)) NT

def scalarLineChange : NR ⟶ (res).obj NT :=
  ModuleCat.ofHom (X := NR) (Y := (res).obj NT)
    { toFun := h, map_add' := h.map_add, map_smul' := h.map_mul }

/-- Coefficient change of the ordinary constant lines as a sheaf morphism. -/
def constantLineChange : CR ⟶ (restrictCoeff S h).obj CT :=
  let g := (Functor.const S.Etaleᵒᵖ).map (scalarLineChange h) ≫
    (Functor.constComp _ NT (res)).inv ≫ Functor.whiskerRight (toSheafify J ((Functor.const _).obj NT)) (res)
  ⟨sheafifyLift J g ((restrictCoeff S h).obj CT).property⟩

private theorem constantLineChange_unit (U : S.Etaleᵒᵖ) (t : R) :
    (constantLineChange (S := S) h).hom.app U ((toSheafify J ((Functor.const _).obj NR)).app U t) =
    (toSheafify J ((Functor.const _).obj NT)).app U (h t) := by
  let g := (Functor.const S.Etaleᵒᵖ).map (scalarLineChange h) ≫
    (Functor.constComp _ NT (res)).inv ≫ Functor.whiskerRight (toSheafify J ((Functor.const _).obj NT)) (res)
  exact ConcreteCategory.congr_hom (congr_app
    (toSheafify_sheafifyLift J g ((restrictCoeff S h).obj CT).property) U) t

theorem constantLineChange_stalk (x : ↑((Φ).sheafFiber.obj CR)) :
    (constantModuleGerm p NT).hom (semilinearStalkMap h (constantLineChange h) (Φ) x) =
      h ((constantModuleGerm p NR).hom x) := by
  let c := constantModuleGerm p NR
  let c' := constantModuleGerm p NT
  let v := c.hom x
  obtain ⟨U,y,_,_⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (CR).obj) x
  have hx : x = (Φ).toPresheafFiber U y (CR).obj ((toSheafify J ((Functor.const _).obj NR)).app (op U) v) :=
    (c.hom_inv_id_apply x).symm.trans (ConcreteCategory.congr_hom ((Φ).sheafFiberConstantSheafIso_inv NR U y) v)
  change c'.hom (semilinearStalkMap h (constantLineChange h) (Φ) x) = h v
  rw [hx, semilinearStalkMap_germ, constantLineChange_unit]
  exact ConcreteCategory.congr_hom ((Φ).toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom NT U y) (h v)

theorem restrictedModuleGerm (F : Sheaf J (ModuleCat.{0} T)) {U : S.Etale} (y : (Φ).fiber.obj U)
    (s : F.obj.obj (op U)) :
    ((Φ).sheafFiberCompIso (res)).inv.app F ((Φ).toPresheafFiber U y F.obj s) =
      (Φ).toPresheafFiber U y ((restrictCoeff S h).obj F).obj s := by
  let e := ((Φ).sheafFiberCompIso (res)).app F
  apply e.toLinearEquiv.injective
  exact (e.inv_hom_id_apply _).trans (ConcreteCategory.congr_hom
    ((Φ).toPresheafFiber_presheafFiberCompIso_hom_app (res) U y F.obj) s).symm

theorem semilinearStalkMap_precompose {F F' : Sheaf J (ModuleCat.{0} R)} {G : Sheaf J (ModuleCat.{0} T)}
    (a : F ⟶ F') (v : F' ⟶ (restrictCoeff S h).obj G) (x : ↑((Φ).sheafFiber.obj F)) :
    semilinearStalkMap h (a ≫ v) (Φ) x = semilinearStalkMap h v (Φ) ((Φ).sheafFiber.map a x) :=
  congrArg (((Φ).sheafFiberCompIso (res)).hom.app G) (ConcreteCategory.congr_hom ((Φ).sheafFiber.map_comp a v) x)

theorem semilinearStalkMap_postcompose {F : Sheaf J (ModuleCat.{0} R)} {G G' : Sheaf J (ModuleCat.{0} T)}
    (v : F ⟶ (restrictCoeff S h).obj G) (a : G ⟶ G') (x : ↑((Φ).sheafFiber.obj F)) :
    semilinearStalkMap h (v ≫ (restrictCoeff S h).map a) (Φ) x =
      (Φ).sheafFiber.map a (semilinearStalkMap h v (Φ) x) :=
  (congrArg (((Φ).sheafFiberCompIso (res)).hom.app G') (ConcreteCategory.congr_hom
    ((Φ).sheafFiber.map_comp v ((restrictCoeff S h).map a)) x)).trans
      (ConcreteCategory.congr_hom (((Φ).sheafFiberCompIso (res)).hom.naturality a) ((Φ).sheafFiber.map v x))

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
local notation "𝒮" => Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e))
local notation "J" => Scheme.smallEtaleTopology 𝒮
local notation "D" n => torsionTwistedDual m d e n k
local notation "R" n => ZMod (2^n)
local notation "r" n => EllipticHalving.levelReduction n
local notation "incl" n => algebraMap (R n) (Level k n)
local notation "s" n => reduce k (Nat.le_succ n)
local notation "N" n => ModuleCat.of (R n) (R n)
set_option quotPrecheck false in
local notation "C" n => Functor.obj (constantSheaf J (ModuleCat.{0} (R n))) (N n)
local notation "E" n => Functor.obj (restrictCoeff 𝒮 (incl n)) (D n)
local notation "L" n => levelOrdinaryDualForm (k := k) m d e n

/-- The transition of the twisted dual after restricting every level to
its ordinary coefficient ring. -/
def ordinarySourceReduction (n : ℕ) : (E (n+1)) ⟶ (restrictCoeff 𝒮 (r n)).obj (E n) :=
  (restrictCoeff 𝒮 (incl (n+1))).map (torsionTwistedDualReduction k m d e n) ≫
    (restrictSquareIso 𝒮 (r n) (incl (n+1)) (incl n) (s n) (RingHom.ext_zmod _ _)).inv.app (D n)

/-- The two global sheaf morphisms in the adjacent ordinary coefficient
square agree at every precision. -/
def OrdinaryDualSheafSquares (a : ∀ n, L n) : Prop :=
  ∀ n, a (n+1) ≫ constantLineChange (r n) =
    ordinarySourceReduction m d e n ≫ (restrictCoeff 𝒮 (r n)).map (a n)

variable (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
local notation "F₀" => RatFunc K
local notation "Ω₀" => GenericPoint K
local notation "q" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap F₀ Ω₀) f))
local notation "Φ" => Scheme.pointSmallEtale q
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) m d e RatFunc.X f over
local notation "M" => coherentDualGerms m d e RatFunc.X f over root b
local notation "ordinary" => ordinaryDualValue m d e f over root
local notation "Δ" n => twistedDualStalkReduction (k := k) (Ω := Ω₀) m d e f n
set_option quotPrecheck false in
local notation "eSt" n => ((Φ).sheafFiberCompIso (ModuleCat.restrictScalars.{0} (incl n))).app (D n)

theorem ordinarySourceReduction_stalk (n : ℕ) (x : ↑((Φ).sheafFiber.obj (D (n+1)))) :
    semilinearStalkMap (r n) (ordinarySourceReduction m d e n) (Φ) ((eSt (n+1)).inv x) =
      (eSt n).inv ((Δ n) x) := by
  obtain ⟨U,y,sx,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (D (n+1)).obj) x
  have hi := restrictedModuleGerm (incl (n+1)) q (D (n+1)) y sx
  have step := semilinearStalkMap_germ (s n) (torsionTwistedDualReduction k m d e n) (Φ) y sx
  have lo := restrictedModuleGerm (incl n) q (D n) y ((torsionTwistedDualReduction k m d e n).hom.app (op U) sx)
  exact (congrArg (semilinearStalkMap (r n) (ordinarySourceReduction m d e n) (Φ)) hi).trans
    ((semilinearStalkMap_germ (r n) (ordinarySourceReduction m d e n) (Φ) y sx).trans
      (lo.symm.trans (congrArg (fun w ↦ (eSt n).inv w) step.symm)))

private def reductionValue (n : ℕ) (u : (E (n+1)) ⟶ (restrictCoeff 𝒮 (r n)).obj (C n))
    (x : ↑((Φ).sheafFiber.obj (D (n+1)))) : R n :=
  (constantModuleGerm q (N n)).hom (semilinearStalkMap (r n) u (Φ) ((eSt (n+1)).inv x))

include over in
private theorem reductionValue_injective (n : ℕ) : Function.Injective (reductionValue (k := k) m d e f n) := by
  intro u v eq
  let change := (ModuleCat.restrictScalars.{0} (r n))
  let eC := (constantCommuteCompose J change).app (N n)
  apply genericStalkMap_injective q (pencilPoint_isGeneric m d e f over) (E (n+1)) _
    (P := fun _ ↦ True) ((Sheaf.isLocallyConstantIn_constantSheaf (P := fun _ ↦ True) trivial).of_iso eC.symm)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let c := constantModuleGerm q (N n)
  let e' := ((Φ).sheafFiberCompIso change).app (C n)
  have ht := congrFun eq ((eSt (n+1)).hom x)
  change c.hom (e'.hom ((Φ).sheafFiber.map u ((eSt (n+1)).inv ((eSt (n+1)).hom x)))) =
    c.hom (e'.hom ((Φ).sheafFiber.map v ((eSt (n+1)).inv ((eSt (n+1)).hom x)))) at ht
  rw [(eSt (n+1)).hom_inv_id_apply] at ht
  exact e'.toLinearEquiv.injective (c.toLinearEquiv.injective ht)

private theorem reductionValue_left (n : ℕ) (a : L (n+1)) (x : ↑((Φ).sheafFiber.obj (D (n+1)))) :
    reductionValue m d e f n (a ≫ constantLineChange (r n)) x =
      (r n) (scalarDualGerm (D (n+1)) q a x) :=
  (congrArg ((constantModuleGerm q (N n)).hom)
    (semilinearStalkMap_precompose (r n) q a (constantLineChange (r n)) ((eSt (n+1)).inv x))).trans
      (constantLineChange_stalk (r n) q _)

private theorem reductionValue_right (n : ℕ) (a : L n) (x : ↑((Φ).sheafFiber.obj (D (n+1)))) :
    reductionValue m d e f n (ordinarySourceReduction m d e n ≫ (restrictCoeff 𝒮 (r n)).map a) x =
      scalarDualGerm (D n) q a ((Δ n) x) :=
  congrArg ((constantModuleGerm q (N n)).hom)
    ((semilinearStalkMap_postcompose (r n) q (ordinarySourceReduction m d e n) a ((eSt (n+1)).inv x)).trans
      (congrArg ((Φ).sheafFiber.map a) (ordinarySourceReduction_stalk m d e f n x)))

include over in
private theorem sheafSquare_iff_stalk (n : ℕ) (ah : L (n+1)) (al : L n) :
    (ah ≫ constantLineChange (r n) = ordinarySourceReduction m d e n ≫ (restrictCoeff 𝒮 (r n)).map al) ↔
    ∀ x, (r n) (scalarDualGerm (D (n+1)) q ah x) = scalarDualGerm (D n) q al ((Δ n) x) := by
  constructor
  · intro h x
    exact (reductionValue_left m d e f n ah x).symm.trans
      ((congrArg (fun u ↦ reductionValue m d e f n u x) h).trans (reductionValue_right m d e f n al x))
  · intro h
    apply reductionValue_injective m d e f over n
    funext x
    exact (reductionValue_left m d e f n ah x).trans ((h x).trans (reductionValue_right m d e f n al x).symm)

/-- The definition of compatibility on coherent generic germs is equivalent
to equality of global site morphisms in every adjacent sheaf square. -/
theorem ordinaryDualSheafSquares_iff (a : ∀ n, L n) : OrdinaryDualSheafSquares m d e a ↔
    ∀ i j (ij : i ≤ j) (v : M),
      ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v := by
  have step (v : M) (n : ℕ) : (Δ n) (v.val (n+1)) = v.val n :=
    ((mem_coherentDualGerms_iff_stalkReduction m d e RatFunc.X f over root b v.val).mp v.property) n
  constructor
  · intro squares i j ij v
    induction j, ij using Nat.le_induction with
    | base => simp
    | succ j le ih =>
      let cast := ZMod.castHom (pow_dvd_pow 2 le) (R i)
      have adjacent := ((sheafSquare_iff_stalk m d e f over j (a (j+1)) (a j)).mp (squares j)) (v.val (j+1))
      rw [step] at adjacent
      exact (DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow 2 le) (pow_dvd_pow 2 j.le_succ)) _).symm.trans
        ((congrArg cast adjacent).trans ih)
  · intro h n
    apply (sheafSquare_iff_stalk m d e f over n (a (n+1)) (a n)).mpr
    intro x
    obtain ⟨v,hv⟩ := genericDualGerms_level_surjective m d e f over root (n+1) x
    rw [← hv, step]
    exact h n (n+1) n.le_succ v

/-- The actual families of sheaf maps commuting with the sheaf transitions
are in bijection with the small integral global-section module. -/
def ordinaryDualSheafFamilyEquiv :
    {a : ∀ n, L n // OrdinaryDualSheafSquares m d e a} ≃ integralOrdinaryDualSections m d e f over root :=
  let e' : {a : ∀ n, L n // OrdinaryDualSheafSquares m d e a} ≃ OrdinaryDualFamily m d e f over root := {
    toFun := fun a ↦ ⟨a.val,(ordinaryDualSheafSquares_iff m d e f over root a.val).mp a.property⟩
    invFun := fun a ↦ ⟨a.val,(ordinaryDualSheafSquares_iff m d e f over root a.val).mpr a.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  e'.trans (Equiv.ofBijective _ (ordinaryDualFamilyRealization_bijective m d e f over root))

local notation "S₀" => integralOrdinaryDualSections m d e f over root
local notation "equiv₀" => ordinaryDualSheafFamilyEquiv m d e f over root
local notation "Λ" => Integral k
local notation "valueAt" => evaluateOrdinaryDualForm m d e f over root

theorem recoveredOrdinaryDualForm_value (x : S₀) (n : ℕ) (v : M) :
    modPow k n (x.val v) = valueAt n (((equiv₀).symm x).val n) v := by
  let a := (equiv₀).symm x
  let a' : OrdinaryDualFamily m d e f over root :=
    ⟨a.val,(ordinaryDualSheafSquares_iff m d e f over root a.val).mp a.property⟩
  exact (congrArg (fun y : S₀ ↦ modPow k n (y.val v)) ((equiv₀).apply_symm_apply x).symm).trans
    (ordinaryDualFamilyRealization_value m d e f over root a' n v)

/-- Addition in the small model gives the usual sum of global sheaf
maps at every level. -/
theorem recoveredOrdinaryDualForm_add (x y : S₀) (n : ℕ) :
    ((equiv₀).symm (x+y)).val n = ((equiv₀).symm x).val n + ((equiv₀).symm y).val n := by
  apply evaluateOrdinaryDualForm_injective m d e f over root n
  apply LinearMap.ext
  intro v
  exact (recoveredOrdinaryDualForm_value m d e f over root (x+y) n v).symm.trans
    (((modPow k n).map_add _ _).trans ((congrArg₂ (fun u w : Level k n ↦ u+w)
      (recoveredOrdinaryDualForm_value m d e f over root x n v)
      (recoveredOrdinaryDualForm_value m d e f over root y n v)).trans
      (evaluateOrdinaryDualForm_add m d e f over root n _ _ v).symm))

/-- The group ring acts on the actual families by its scalar
endomorphisms of the source sheaves at each precision. -/
theorem recoveredOrdinaryDualForm_smul (t : Λ) (x : S₀) (n : ℕ) :
    ((equiv₀).symm (t • x)).val n = scaleOrdinaryDualForm m d e n t (((equiv₀).symm x).val n) := by
  apply evaluateOrdinaryDualForm_injective m d e f over root n
  apply LinearMap.ext
  intro v
  exact (recoveredOrdinaryDualForm_value m d e f over root (t • x) n v).symm.trans
    ((congrArg (modPow k n) (x.val.map_smul t v).symm).trans
      ((recoveredOrdinaryDualForm_value m d e f over root x n (t • v)).trans
        (evaluateOrdinaryDualForm_scale m d e f over root n t _ v).symm))

/-- The module whose elements are themselves the global sheaf maps at
every level, with their commutative transition squares. Its carrier lies
in the site universe. The preceding component formulas identify its
operations with addition and scalar precomposition of the sheaf maps. -/
def ordinaryDualSheafSectionModule : ModuleCat.{1} Λ :=
  letI := (equiv₀).addCommGroup
  letI := (equiv₀).addEquiv.module Λ
  ModuleCat.of Λ {a : ∀ n, L n // OrdinaryDualSheafSquares m d e a}

local notation "A₀" => ordinaryDualSheafSectionModule m d e f over root

def ordinaryDualSheafSectionLinearEquiv : ↑(A₀) ≃ₗ[Λ] S₀ :=
  letI := (equiv₀).addCommGroup
  (equiv₀).addEquiv.linearEquiv Λ

/-- Scalar extension vanishes directly for the module of genuine
compatible global sheaf maps, in its original universe. -/
theorem ordinaryDualSheafSectionModule_specialize_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (large : 3 < p) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars (specialize k ι ψ)).obj (A₀)) := by
  let sp := specialize k ι ψ
  let := sp.toAlgebra
  let line := (ModuleCat.restrictScalars.{0} sp).obj (ModuleCat.of Coeff Coeff)
  let : IsScalarTower Λ Coeff line := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let smallZero : Subsingleton (TensorProduct Λ line S₀) := ModuleCat.isZero_iff_subsingleton.mp
    (integralOrdinaryDualSections_specialize_zero m d e f over root ι ψ large nt)
  let u := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Coeff line)
    (ordinaryDualSheafSectionLinearEquiv m d e f over root)
  exact ModuleCat.isZero_iff_subsingleton.mpr u.injective.subsingleton

end DimensionGrowth.FixedSquareEllipticOpen
