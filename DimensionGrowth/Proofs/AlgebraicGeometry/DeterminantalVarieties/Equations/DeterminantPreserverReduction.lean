/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantFrobeniusTransport
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! The classification of finite-field forms of the determinant reduces to a linear preserver
problem over the algebraic closure. The two trace spaces may be different. Fixed-field descent,
the normal and the scalar factor are provided by the reduction. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Linear isomorphisms between trace hyperplanes of the same allowed
normal rank which preserve the determinant extend to the full matrix
space by left and right multiplication, possibly after transposition. -/
def determinantFramePreservers (L : Type) [Field L] (r : ℕ) : Prop :=
  ∀ (n : ℕ) (A B : Vec L n →ₗ[L] Mat L 3) (N P : Mat L 3),
    N.rank=r → P.rank=r → Function.Injective A → Function.Injective B →
    Set.range A={M | (N*M).trace=0} → Set.range B={M | (P*M).trace=0} →
    (∀ x,(A x).det=(B x).det) → ∃ (twist : Bool) (U V : Mat L 3), IsUnit U ∧ IsUnit V ∧
      ∀ x,A x=U*(if twist then (B x)ᵀ else B x)*V

theorem determinantField_effectiveFrame {L : Type} [Field L] [Infinite L] {n : ℕ}
    (F : Poly L n) (G : Vec L n →ₗ[L] Mat L 3) (full : effective F=n) (value : ∀ x,eval x F=(G x).det) :
    Function.Injective G := by
  let K := ternaryMatrixFrame L
  let J := K.symm.toLinearMap.comp G
  let P := (determinantLinearMatrix K.toLinearMap).det
  have eq : F=linearPullback J P := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,value]
    have val : eval (J x) P=(K (J x)).det := ((eval (J x)).map_det _).trans
      (congrArg Matrix.det (determinantLinearMatrix_eval K.toLinearMap _))
    exact (congrArg Matrix.det (K.apply_symm_apply (G x))).symm.trans val.symm
  have inject := fullRank_cubicFrame_injective J P (eq ▸ full)
  exact fun _ _ same ↦ inject (congrArg K.symm same)

/-- Conjugating a geometric frame by any base-field automorphism preserves
its determinant polynomial. Its image is the conjugate trace hyperplane. -/
theorem determinantField_conjugateFrame {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (σ : L ≃ₐ[k] L) (F : Poly k n) (G : Vec L n →ₗ[L] Mat L 3) (N : Mat L 3)
    (inject : Function.Injective G) (image : Set.range G={M | (N*M).trace=0})
    (value : ∀ x,eval x (map (algebraMap k L) F)=(G x).det) :
    ∃ D : Vec L n →ₗ[L] Mat L 3, Function.Injective D ∧ Set.range D={M | (N.map σ*M).trace=0} ∧
      (∀ x,(G x).det=(D x).det) ∧ ∀ z,D (extendVec σ.toRingHom z)=(G z).map σ := by
  let f := σ.toRingHom
  let t := σ.symm.toRingHom
  let back (z : Vec L n) := extendVec t z
  let J : Mat L 3 →+* Mat L 3 := f.mapMatrix
  let D : Vec L n →ₗ[L] Mat L 3 := {
    toFun := fun z ↦ J (G (back z))
    map_add' := by
      intro x y
      rw [show back (x+y)=back x+back y from funext fun i ↦ t.map_add _ _,map_add,map_add]
    map_smul' := by
      intro c x
      change J (G (back (c • x)))=c • J (G (back x))
      rw [show back (c • x)=t c • back x from funext fun i ↦ t.map_mul _ _,map_smul]
      ext i j
      exact (f.map_mul _ _).trans (congrArg (·*f (G (back x) i j)) (σ.apply_symm_apply c)) }
  have fwd (z : Vec L n) : D (extendVec f z)=J (G z) :=
    congrArg (fun x ↦ J (G x)) (funext fun i ↦ σ.symm_apply_apply (z i))
  have injJ : Function.Injective J := fun A B eq ↦ Matrix.ext fun i j ↦ f.injective (congrFun (congrFun eq i) j)
  have trace (M : Mat L 3) : (J N*J M).trace=f (N*M).trace := by
    rw [←map_mul]
    simp [J,Matrix.trace,Matrix.diag,RingHom.mapMatrix_apply,Matrix.map_apply]
  have di : Function.Injective D := by
    intro x y eq
    have h := inject (injJ (show J (G (back x))=J (G (back y)) from eq))
    exact funext fun i ↦ t.injective (congrFun h i)
  refine ⟨D,di,?_,?_,fwd⟩
  · ext M
    constructor
    · rintro ⟨x,rfl⟩
      have van : (N*G (back x)).trace=0 := (show G (back x)∈{M | (N*M).trace=0} from image ▸ Set.mem_range_self (back x))
      exact (trace (G (back x))).trans ((congrArg f van).trans f.map_zero)
    · intro zero
      let B := M.map t
      have jb : J B=M := Matrix.ext fun i j ↦ σ.apply_symm_apply (M i j)
      have van : (N*B).trace=0 := f.injective ((trace B).symm.trans ((jb ▸ zero).trans f.map_zero.symm))
      obtain ⟨z,hz⟩ := (show B∈Set.range G from image.symm ▸ van)
      exact ⟨extendVec f z,(fwd z).trans ((congrArg J hz).trans jb)⟩
  · intro x
    have fixed : f.comp (algebraMap k L)=algebraMap k L := RingHom.ext fun a ↦ σ.commutes a
    have angle := MvPolynomial.map_eval f (back x) (map (algebraMap k L) F)
    rw [MvPolynomial.map_map,fixed,show (⇑f ∘ back x)=x from funext fun i ↦ σ.apply_symm_apply (x i)] at angle
    exact (value x).symm.trans (angle.symm.trans ((congrArg f (value _)).trans (f.map_det _)))

/-- Descent at a specified normal rank only uses the classification
for that rank. -/
theorem determinantField_presentationOfPreserver {k : Type} [Field k] [Fintype k]
    {n r : ℕ} (F : Poly k n) (full : effective F=n)
    (model : (r=0 ∧ determinantModel (geometric F)) ∨ ((r=2 ∨ r=3) ∧ determinantSection (geometric F) r))
    (classify : determinantFramePreservers (Alg k) r) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),(finrank k E=1 ∨ finrank k E=2) ∧
      ∃ (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3),Λ.rank=r ∧ matrixPresentation F L Λ := by
  have frames : ∃ (G : Vec (Alg k) n →ₗ[Alg k] Mat (Alg k) 3) (N : Mat (Alg k) 3),
      N.rank=r ∧ Set.range G={M | (N*M).trace=0} ∧ ∀ x,eval x (geometric F)=(G x).det := by
    rcases model with ⟨rr,G,onto,val⟩|⟨_,N,G,rk,im,val⟩
    · exact ⟨G,0,by rw [rank_zero,rr],by simpa only [zero_mul,trace_zero,Set.ofPred_true] using Set.range_eq_univ.mpr onto,val⟩
    · exact ⟨G,N,rk,im,val⟩
  obtain ⟨G,N,rk,image,val⟩ := frames
  have inj := determinantField_effectiveFrame (geometric F) G ((effective_baseChange (E:=Alg k) F).trans full) val
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
  obtain ⟨D,id,im,det,over⟩ := determinantField_conjugateFrame σ F G N inj image val
  obtain ⟨twist,U,V,hu,hv,glue⟩ := classify n G D N (N.map σ) rk
    ((determinantFrame_rankMap σ.toRingHom N).trans rk) inj id image im det
  have act (z : Vec (Alg k) n) : G (fun i ↦ (z i)^Fintype.card k)=U*determinantFieldFrobenius k twist (G z)*V := by
    change G (extendVec σ.toRingHom z)=_
    rw [glue,over]
    rfl
  obtain ⟨E,ef,fe,alg,deg,L,Λ,rank,pres⟩ := determinantField_twistedPresentation F twist G N U V inj image hu hv act val
  exact ⟨E,ef,fe,alg,by cases twist <;> simp_all,L,Λ,rank.trans rk,pres⟩

theorem formsOfDeterminant_of_preservers (p₀ : ℕ)
    (classify : ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ r : ℕ,r=0 ∨ r=2 ∨ r=3 → determinantFramePreservers (Alg k) r) : Claim.formsOfDeterminant := by
  refine ⟨p₀,?_⟩
  intro k _ _ large n r F full _ model
  exact determinantField_presentationOfPreserver F full model
    (classify k large r (model.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)))

end DimensionGrowth
