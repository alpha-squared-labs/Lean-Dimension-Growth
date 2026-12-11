/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantFrobeniusNormal
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetGeometricFrame
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Descent of an equivariant geometric matrix frame to an exact
split or Hermitian presentation over the residue field. The same
finite field contains the trace normal, the frame and the scalar. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem determinantField_equivariantPresentation (F : Poly k n) (twist : Bool)
    (G : Vec (Alg k) n →ₗ[Alg k] Mat (Alg k) 3) (N : Mat (Alg k) 3)
    (inj : Function.Injective G) (image : Set.range G={M | (N*M).trace=0})
    (equivariant : ∀ z : Vec (Alg k) n,G (fun i ↦ (z i)^Fintype.card k)=determinantFieldFrobenius k twist (G z))
    (g : Alg k) (gn : g≠0)
    (value : ∀ x : Vec k n,algebraMap k (Alg k) (eval x F)=g*(G (extendVec (algebraMap k (Alg k)) x)).det) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),
      finrank k E=(if twist then 2 else 1) ∧ ∃ (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3),
        Λ.rank=N.rank ∧ matrixPresentation F L Λ := by
  let q := Fintype.card k
  let ι := algebraMap k (Alg k)
  let I : Vec k n →ₗ[k] Vec (Alg k) n := LinearMap.pi fun i ↦ (Algebra.linearMap k (Alg k)).comp (LinearMap.proj i)
  let W := (G.restrictScalars k).comp I
  have iz (x : Vec k n) : (fun i ↦ (I x i)^q)=I x := funext fun i ↦
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mpr ⟨x i,rfl⟩
  have rational (x : Vec k n) : determinantFieldFrobenius k twist (W x)=W x :=
    (equivariant (I x)).symm.trans (congrArg G (iz x))
  have over (z : Vec (Alg k) n) : (N*G z).trace=0 :=
    (show G z∈{M | (N*M).trace=0} from image ▸ Set.mem_range_self z)
  have normal (M : Mat (Alg k) 3) (van : (N*M).trace=0) : (determinantFieldFrobenius k twist N*M).trace=0 := by
    have mem : M∈Set.range G := image.symm ▸ van
    obtain ⟨z,rfl⟩ := mem
    choose y eq using fun i ↦ IsAlgClosed.exists_pow_nat_eq (z i) (n:=q) Fintype.card_pos
    have back : determinantFieldFrobenius k twist (G y)=G z := (equivariant y).symm.trans (congrArg G (funext eq))
    rw [←back,determinantField_frobeniusTrace,over,zero_pow Fintype.card_pos.ne']
  obtain ⟨a,an,normalized⟩ := determinantField_fixedNormal twist N normal
  obtain ⟨E,ef,fe,alg,φ,degree,coordinates⟩ := determinantField_fixedCoordinates k twist
  let : Field E := ef
  let : Fintype E := fe
  let : Algebra k E := alg
  let J : Mat E 3 →ₐ[k] Mat (Alg k) 3 := φ.mapMatrix
  have inject : Function.Injective J := by
    intro A B eq
    exact Matrix.ext fun i j ↦ φ.injective (congrFun (congrFun eq i) j)
  obtain ⟨Λ,hermΛ,normalLift⟩ := (coordinates _).mp normalized
  choose M fixed lift using fun x ↦ (coordinates _).mp (rational x)
  have matchM (x : Vec k n) : J (M x)=W x := lift x
  let L : Vec k n →ₗ[k] Mat E 3 := {
    toFun := M
    map_add' := fun x y ↦ inject (by rw [map_add,matchM,matchM,matchM,map_add])
    map_smul' := fun c x ↦ inject (by change J (M (c • x))=J.toLinearMap (c • M x)
                                      rw [J.toLinearMap.map_smul,matchM,W.map_smul]
                                      exact congrArg (c • ·) (matchM x).symm) }
  have liftL (x : Vec k n) : J (L x)=G (I x) := matchM x
  have il : Function.Injective L := by
    intro x y eq
    have coords := inj ((liftL x).symm.trans ((congrArg J eq).trans (liftL y)))
    exact funext fun i ↦ ι.injective (congrFun coords i)
  have rank : Λ.rank=N.rank := calc
    _ = (Λ.map φ).rank := (determinantFrame_rankMap φ.toRingHom Λ).symm
    _ = N.rank := by rw [normalLift,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero an)]
  have trace (B : Mat E 3) : (Λ*B).trace=0 ↔ (N*J B).trace=0 := by
    have compat : φ (Λ*B).trace=a*(N*J B).trace := calc
      _ = (J (Λ*B)).trace := by simp [J,Matrix.trace,Matrix.diag,AlgHom.mapMatrix_apply,Matrix.map_apply]
      _ = _ := by rw [map_mul,show J Λ=a • N from normalLift,Matrix.smul_mul,trace_smul]; rfl
    rw [←map_eq_zero_iff φ φ.injective,compat,mul_eq_zero]
    exact or_iff_right an
  have rangeL : Set.range L={B | (finrank k E=2 → frobeniusAdj (k:=k) B=B) ∧ (Λ*B).trace=0} := by
    ext B
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fixed x,(trace _).mpr ((liftL x).symm ▸ over (I x))⟩
    · rintro ⟨herm,van⟩
      have zr : J B∈Set.range G := image.symm ▸ (trace B).mp van
      obtain ⟨z,eq⟩ := zr
      have rat : determinantFieldFrobenius k twist (J B)=J B := (coordinates _).mpr ⟨B,herm,rfl⟩
      have fixedZ := inj ((equivariant z).trans ((congrArg (determinantFieldFrobenius k twist) eq).trans (rat.trans eq.symm)))
      choose x hx using fun i ↦ (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=k) (z i)).mp (congrFun fixedZ i)
      exact ⟨x,inject ((liftL x).trans ((congrArg G (show I x=z from funext hx)).trans eq))⟩
  let τ := φ.toRingHom
  have values (x : Vec k n) : τ (algebraMap k E (eval x F))=g*τ (L x).det := by
    calc
      _ = g*(G (I x)).det := (φ.commutes _).trans (value x)
      _ = g*τ (L x).det := congrArg (g*·) ((congrArg Matrix.det (liftL x).symm).trans (τ.map_det _).symm)
  refine ⟨E,ef,fe,alg,degree,L,Λ,rank,il,rangeL,hermΛ,?_⟩
  by_cases existsDet : ∃ x : Vec k n,(L x).det≠0
  · obtain ⟨x,nz⟩ := existsDet
    let c := algebraMap k E (eval x F)/(L x).det
    have scale : τ c=g := by
      rw [show c=algebraMap k E (eval x F)/(L x).det from rfl,map_div₀,values,
        mul_div_cancel_right₀ _ ((map_ne_zero τ).mpr nz)]
    exact ⟨c,fun zero ↦ gn (scale.symm.trans ((congrArg τ zero).trans τ.map_zero)),fun y ↦
      τ.injective ((values y).trans (by rw [map_mul,scale]))⟩
  · refine ⟨1,one_ne_zero,fun x ↦ τ.injective ?_⟩
    have zero : (L x).det=0 := by by_contra nz; exact existsDet ⟨x,nz⟩
    rw [one_mul,values,zero,map_zero,mul_zero]

end DimensionGrowth
