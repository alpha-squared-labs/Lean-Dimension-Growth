/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The nonzero-output endpoint on the original cubic in the eight-variable endpoint estimates. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n s f t : ℕ}

private theorem linearBlock_baseChange (L : Vec k n →ₗ[k] Vec k s)
    (U : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) s)
    (over : ∀ z, U (extendVec (algebraMap k (Alg k)) z)=extendVec (algebraMap k (Alg k)) (L z)) :
    U=(L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin := by
  apply (Pi.basisFun (Alg k) (Fin n)).ext
  intro i
  have axis : extendVec (algebraMap k (Alg k)) (Pi.single i (1:k))=Pi.single i 1 := by
    funext j
    simp [extendVec,Pi.single_apply,apply_ite]
  simp only [Pi.basisFun_apply]
  rw [←axis,over,geometricQuotient_extendVec]

/-- The geometric endpoint is on the given cubic, with the given quadrics
and a bounded open defined over the residue field. The last equality retains
the original scalar normalization, displacement and frequency. -/
theorem nonzeroOutput_endpointOfFrame [Fintype k] (char : 3<ringChar k)
    (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (F : Poly k (f+t)) (hom : F.IsHomogeneous 3)
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defined : ∀ i, M.outputs i=geometric (H.outputs i))
    (model : ∀ a x, eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) :
    ∃ E : Endpoint k (f+t) f t, E.F=F ∧ endpointFrameOver E e ∧ E.H=M.outputs ∧
      E.G=geometric H.residual ∧ E.normalOpen={y | M.mapValue y≠0} ∧
      complexity E.openSet ((f+t)+f+2) ∧ algebraicSet E.openSetᶜ ∧
      ∀ (ψ : AddChar k ℂ) h l, E.original ψ h l true =
        scalarPiece ψ F {x | H.mapValue (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l := by
  classical
  let φ := algebraMap k (Alg k)
  obtain ⟨J,over⟩ := rationalEndpointFrame_scalarExtension e
  let L := (LinearMap.fst k (Vec k f) (Vec k t)).comp e.toLinearMap
  let N := (LinearMap.snd k (Vec k f) (Vec k t)).comp e.toLinearMap
  let JL := (LinearMap.fst (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp J.toLinearMap
  let JN := (LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp J.toLinearMap
  have left := linearBlock_baseChange L JL (fun z ↦ congrArg Prod.fst (over z))
  have right := linearBlock_baseChange N JN (fun z ↦ congrArg Prod.snd (over z))
  let Q (i : Fin f) := linearPullback N (H.outputs i)
  let P (i : Fin f) := linearPullback L (X i)
  let R := linearPullback N H.residual
  have polynomial : F=(∑ i,P i*Q i)+R := by
    have size : 3 ≤ Fintype.card k := char.le.trans (Nat.le_of_dvd Fintype.card_pos
      ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    apply hom.funext_of_le_card _ _ (by rw [Cardinal.mk_fintype]; exact_mod_cast size)
    · exact (IsHomogeneous.sum _ _ 3 fun i _ ↦
        (homogeneous_linearPullback L (isHomogeneous_X k i)).mul (homogeneous_linearPullback N (H.quadratic i))).add
        (homogeneous_linearPullback N H.cubic)
    · intro x
      simpa only [P,Q,R,map_add,map_sum,map_mul,eval_linearPullback,eval_X,L,N,LinearMap.comp_apply,
        LinearMap.fst_apply,LinearMap.snd_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply,dot,NormalForms.mapValue]
        using model (e x).1 (e x).2
  have read (x : Vec (Alg k) (f+t)) (i) : eval x (geometric (Q i))=M.mapValue (J x).2 i := by
    dsimp only [Q]
    rw [geometric,linearPullback_baseChange,eval_linearPullback,←right,NormalForms.mapValue,defined]
    rfl
  let O : Set (Vec (Alg k) (f+t)) := {x | ∃ i,eval x (geometric (Q i))≠0}
  have op (x) : x∈O ↔ M.mapValue (J x).2≠0 := by
    simp [O,read,funext_iff]
  let E : Endpoint k (f+t) f t := {
    F := F, openSet := O, normalOpen := {y | M.mapValue y≠0}, frame := J,
    H := M.outputs, quad := M.quadratic, G := geometric H.residual, cubic := H.cubic.map φ,
    open_eq := op,
    descent := by
      intro σ x
      have fixed : σ.toRingHom.comp φ=φ := RingHom.ext fun a ↦ σ.commutes a
      have mapped (i) : eval (extendVec σ.toRingHom x) (geometric (Q i))=σ (eval x (geometric (Q i))) := by
        have eq := MvPolynomial.map_eval σ.toRingHom x (geometric (Q i))
        rw [geometric,MvPolynomial.map_map,fixed] at eq
        exact eq.symm
      simp only [O,Set.mem_ofPred_eq,mapped,map_ne_zero]
    eqn := by
      intro x
      rw [polynomial]
      simp only [geometric,map_add,map_sum,map_mul,P,Q,R,linearPullback_baseChange,eval_linearPullback,
        MvPolynomial.map_X,eval_X,←left,←right,defined,dot]
      rfl }
  have closed : algebraicSet Oᶜ := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le _)
    rintro ⟨i,ne⟩
    exact ne (hx (geometric (Q i)) (fun y hy ↦ by_contra fun no ↦ hy ⟨i,no⟩))
  let chart (i : Fin f) : Chart (Alg k) (f+t) := ⟨[],[geometric (Q i)]⟩
  have cx : complexity O ((f+t)+f+2) := by
    refine ⟨by omega,List.ofFn chart,by simp;omega,?_,?_⟩
    · intro V h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      have deg := ((homogeneous_linearPullback N (H.quadratic i)).map φ).totalDegree_le
      exact ⟨by simp [chart],fun g hg ↦ by
        have eq : g=geometric (Q i) := by simpa [chart] using hg
        exact eq ▸ deg.trans (by omega)⟩
    · ext x
      simp [O,chart,Chart.carrier]
  refine ⟨E,rfl,over,rfl,rfl,rfl,cx,closed,?_⟩
  intro ψ h l
  rw [original_pair_scalarPiece]
  have grid : {x : Vec k (f+t) | geomGrid E.openSet x}={x | H.mapValue (e x).2≠0} := by
    ext x
    change (extendVec φ x∈O) ↔ _
    rw [op,over]
    have comp : M.mapValue (extendVec φ (e x).2)=extendVec φ (H.mapValue (e x).2) := by
      funext i
      rw [NormalForms.mapValue,defined]
      exact (MvPolynomial.map_eval ..).symm
    rw [comp]
    simp [extendVec,funext_iff]
  rw [grid]

/-- The geometric row is evaluated at the scalar extension of the original
joint displacement and frequency, including both blocks of the dual frame. -/
theorem endpointFrameOver_twistFrame (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e) (h l : Vec k n) :
    normalPair_twistFrame E.frame (Fin.append (extendVec (algebraMap k (Alg k)) h)
      (extendVec (algebraMap k (Alg k)) l)) =
      extendVec (algebraMap k (Alg k)) (normalPair_twistFrame e (Fin.append h l)) := by
  let φ := algebraMap k (Alg k)
  have tangent : extendVec φ (tangentCovector e l)=tangentCovector E.frame (extendVec φ l) := by
    funext i
    change φ (dot l (e.symm (0,Pi.single i 1)))=_
    rw [endpoint_extendDot]
    apply congrArg (dot (extendVec φ l))
    apply E.frame.injective
    rw [over,e.apply_symm_apply,E.frame.apply_symm_apply]
    ext j <;> simp [extendVec,Pi.single_apply,apply_ite]
  have append {a b : ℕ} (x : Vec k a) (y : Vec k b) :
      extendVec φ (Fin.append x y)=Fin.append (extendVec φ x) (extendVec φ y) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  rw [normalPair_twistFrame_apply,normalPair_twistFrame_apply]
  rw [show front (n:=n) (Fin.append (extendVec φ h) (extendVec φ l))=extendVec φ h from
        funext fun _ ↦ Fin.append_left ..,
      show back (m:=n) (Fin.append (extendVec φ h) (extendVec φ l))=extendVec φ l from
        funext fun _ ↦ Fin.append_right ..,
      show front (n:=n) (Fin.append h l)=h from funext fun _ ↦ Fin.append_left ..,
      show back (m:=n) (Fin.append h l)=l from funext fun _ ↦ Fin.append_right ..,
      over,append,append,append,rationalEndpointFrame_frequency E e over l,tangent]

end DimensionGrowth
