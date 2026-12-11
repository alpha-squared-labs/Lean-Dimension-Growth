/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerTransfer

/-! Counting a finite subgroup in the kernel of [r]−Fr by translating
the generic point and counting roots on the Kummer line. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped WeierstrassCurve Classical
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open DimensionGrowth.EllipticKummerDegree (xDegree)
open DimensionGrowth.EllipticKummerGeneric
open DimensionGrowth.EllipticKummerTransfer
namespace DimensionGrowth.EllipticKummerKernel

variable {k : Type} [Field k]

/-- The polynomial cutting out a fibre of a nonconstant rational
function on the affine Kummer line stays nonzero over every extension. -/
private theorem fibre_ne_zero {L : Type} [Field L] [Algebra k L] (v : RatFunc k)
    (pos : 0 < xDegree v) (w : L) :
    v.num.map (algebraMap k L) - C w * v.denom.map (algebraMap k L) ≠ 0 := by
  let φ := algebraMap k L
  intro eq
  have he := sub_eq_zero.mp eq
  have ld := congrArg (fun g : L[X] ↦ g.coeff v.denom.natDegree) he
  simp only [coeff_map,coeff_C_mul,coeff_natDegree,v.monic_denom.leadingCoeff,map_one,mul_one] at ld
  let t := v.num.coeff v.denom.natDegree
  have poly : v.num=C t*v.denom := by
    apply Polynomial.map_injective φ φ.injective
    rw [Polynomial.map_mul,Polynomial.map_C,show φ t=w from ld]
    exact he
  have cn : v=RatFunc.C t := by
    rw [← v.num_div_denom,poly,map_mul,RatFunc.algebraMap_C,mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero v.denom_ne_zero)]
  simp [cn,xDegree] at pos

private theorem fibre_degree {L : Type} [Field L] [Algebra k L] (v : RatFunc k) (w:L) :
    (v.num.map (algebraMap k L) - C w * v.denom.map (algebraMap k L)).natDegree ≤ xDegree v := by
  apply (natDegree_sub_le ..).trans
  apply max_le_max
  · exact natDegree_map_le
  · exact (natDegree_C_mul_le ..).trans natDegree_map_le

variable [Fintype k]

def integerMinus (W : WeierstrassCurve k) (r : ℤ) (L : Type) [Field L] [Algebra k L] [DecidableEq L] :
    (W⁄L).toAffine.Point →+ (W⁄L).toAffine.Point :=
  r • AddMonoidHom.id _ - Affine.Point.map (W':=W) (FiniteField.frobeniusAlgHom k L)

private theorem integerMinus_natural {M L : Type} [Field M] [Algebra k M] [DecidableEq M]
    [Field L] [Algebra k L] [DecidableEq L] (W : WeierstrassCurve k) (r : ℤ) (φ : M →ₐ[k] L)
    (P : (W⁄M).toAffine.Point) :
    Affine.Point.map (W':=W) φ (integerMinus W r M P) =
      integerMinus W r L (Affine.Point.map (W':=W) φ P) := by
  simp only [integerMinus,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,AddMonoidHom.id_apply,
    map_sub,map_zsmul]
  rw [map_frobenius]

variable [NeZero (2:F k)]

private theorem numerator_relation {L : Type} [Field L] [Algebra k L] [DecidableEq L]
    (a b c : k) [(curve a b c).IsElliptic] (r : ℤ)
    (P : ((curve a b c)⁄L).toAffine.Point) (tr : Transcendental k (P.xRep 0)) :
    let D := genericCubic a b c
    let W := curve a b c
    let η := genericPoint a b c
    let v := rationalX D W (r • η - frobenius D W η)
    v.num.aeval (P.xRep 0) = (integerMinus W r L P).xRep 0 * v.denom.aeval (P.xRep 0) := by
  intro D W η v
  let A := r • η - frobenius D W η
  let ι := algebraMap (F k) (K D)
  obtain ⟨φ,hφ⟩ := exists_generic_embedding a b c P tr
  have hx : φ (ι RatFunc.X)=P.xRep 0 :=
    (xRep_map W φ η.val).symm.trans (congrArg (fun Q : (W⁄L).toAffine.Point ↦ Q.xRep 0) hφ)
  have hh : φ.toRingHom.comp (polynomialMap D) = (Polynomial.aeval (P.xRep 0)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro t
      change φ (algebraMap k (K D) t) = aeval (P.xRep 0) (C t)
      rw [φ.commutes,aeval_C]
    · exact hx.trans (Polynomial.aeval_X ..).symm
  have hc : φ (ι v) = (integerMinus W r L P).xRep 0 := by
    have eq : ι v=A.val.xRep 0 := rationalX_eq D W A
    rw [eq]
    refine (xRep_map W φ A.val).symm.trans ?_
    exact congrArg (fun Q : (W⁄L).toAffine.Point ↦ Q.xRep 0)
      ((integerMinus_natural W r φ η.val).trans (congrArg (integerMinus W r L) hφ))
  have raw : algebraMap k[X] (F k) v.num = v * algebraMap k[X] (F k) v.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero v.denom_ne_zero)).mp v.num_div_denom
  have eq := congrArg (φ.toRingHom.comp ι) raw
  change (φ.toRingHom.comp (polynomialMap D)) v.num = _ at eq
  change _ = (φ.toRingHom.comp ι) (v * algebraMap k[X] (F k) v.denom) at eq
  rw [map_mul] at eq
  change (φ.toRingHom.comp (polynomialMap D)) v.num = φ (ι v) * (φ.toRingHom.comp (polynomialMap D)) v.denom at eq
  rw [hh,hc] at eq
  exact eq

attribute [local instance] Polynomial.algebra

/-- Translation places any finite subset of the kernel in one
Kummer fibre. Each abscissa contributes at most two points. -/
theorem kernel_finset_bound {M : Type} [Field M] [Algebra k M] [IsAlgClosed M] [DecidableEq M]
    (a b c : k) [(curve a b c).IsElliptic] (r : ℤ)
    (S : Finset ((curve a b c)⁄M).toAffine.Point)
    (ker : ∀ T ∈ S, integerMinus (curve a b c) r M T=0) :
    let D := genericCubic a b c
    let W := curve a b c
    let η := genericPoint a b c
    let d := degree D W (r • η - frobenius D W η)
    0 < d → S.card ≤ 2*d := by
  intro D W η d pos
  let L := AlgebraicClosure (RatFunc M)
  let E := (W⁄L).toAffine.Point
  let φ := IsScalarTower.toAlgHom k M L
  let e := Affine.Point.map (W':=W) φ
  obtain ⟨G,tr⟩ := exists_transcendental_point a b c M
  let trn : (W⁄M).toAffine.Point ↪ E := ⟨fun T ↦ G+e T,fun _ _ eq ↦
    Affine.Point.map_injective (W':=W) φ (add_left_cancel eq)⟩
  let Ω := S.map trn
  let v := rationalX D W (r • η - frobenius D W η)
  let w := (integerMinus W r L G).xRep 0
  let U := v.num.map (algebraMap k L)-C w * v.denom.map (algebraMap k L)
  let roots := U.roots.toFinset
  have nz : U≠0 := fibre_ne_zero v pos w
  have maps : (Ω : Set E).MapsTo (fun P ↦ P.xRep 0) roots := by
    rintro P hp
    obtain ⟨T,hT,rfl⟩ := Finset.mem_map.mp hp
    have gen := (translate_transcendental a b c G tr T).of_tower_top k
    have val : integerMinus W r L (trn T) = integerMinus W r L G := by
      change integerMinus W r L (G+e T) = _
      rw [map_add,←integerMinus_natural W r φ,ker T hT,map_zero,add_zero]
    have eq := numerator_relation a b c r (trn T) gen
    change v.num.aeval ((trn T).xRep 0) =
      (integerMinus W r L (trn T)).xRep 0 * v.denom.aeval ((trn T).xRep 0) at eq
    rw [val] at eq
    change _ ∈ U.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots nz]
    simpa [Polynomial.IsRoot,U,Polynomial.eval_map,Polynomial.aeval_def,w,sub_eq_zero] using eq
  have fibres (y : L) :
      (Ω.filter (fun P ↦ P.xRep 0=y)).card ≤ 2 := by
    apply (Finset.card_le_card (t:=Ω.filter (fun P ↦ P.xRep=![y,1])) ?_).trans
      (Affine.Point.card_filter_xRep_le_two Ω _)
    intro P hp
    obtain ⟨hp,xy⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    have non : P ≠ 0 := by
      obtain ⟨T,_,rfl⟩ := Finset.mem_map.mp hp
      intro zero
      have gen := translate_transcendental a b c G tr T
      apply gen
      change IsAlgebraic M ((trn T).xRep 0)
      rw [zero]
      exact isAlgebraic_one
    cases P with
    | zero => exact (non rfl).elim
    | some x z h => change x=y at xy; subst x; rfl
  have size : Ω.card ≤ 2*roots.card := calc
    _ = ∑ y ∈ roots, (Ω.filter (fun P ↦ P.xRep 0=y)).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ roots, 2 := Finset.sum_le_sum fun y _ ↦ fibres y
    _ = _ := by simp [Nat.mul_comm]
  have root_bound : roots.card ≤ d := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' U).trans (fibre_degree v w))
  exact (Finset.card_map _ ▸ size).trans (Nat.mul_le_mul_left 2 root_bound)

end DimensionGrowth.EllipticKummerKernel
