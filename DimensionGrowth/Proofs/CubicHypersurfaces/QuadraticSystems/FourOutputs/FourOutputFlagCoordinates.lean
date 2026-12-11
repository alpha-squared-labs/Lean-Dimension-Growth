/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputRationalFlag

/-! Compatible ground-field and geometric coordinates for the descended
three-plane inside the six-dimensional orbit hull. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private def assembleFlagFrame (r : Vec k 8 ≃ₗ[k] (Vec k 6 × Vec k 2))
    (j : Vec k 6 ≃ₗ[k] (Vec k 3 × Vec k 3)) : Vec k 8 ≃ₗ[k] (Vec k 3 × Vec k (3+2)) :=
  (((r.trans (j.prodCongr (LinearEquiv.refl k _))).trans (LinearEquiv.prodAssoc k _ _ _)).trans
    ((LinearEquiv.refl k _).prodCongr (splitEndpointCoordinates k 3 2).symm))

private theorem appendExtension {K : Type} [Field K] (ι : k →+* K) {r s : ℕ}
    (a : Vec k r) (b : Vec k s) :
    Fin.append (extendVec ι a) (extendVec ι b) = extendVec ι (Fin.append a b) := by
  funext i
  cases i using Fin.addCases <;> simp [extendVec,Fin.append_left,Fin.append_right]

/-- A simultaneous flag basis and its scalar extension identify the first
three directions with the common core and the last two coordinates with
the quotient by the hull. -/
theorem endpointFourOutput_flagCoordinates (I B : Submodule k (Vec k 8))
    (ri : finrank k I = 3) (rb : finrank k B = 6) (inc : I ≤ B) :
    let ι := algebraMap k (Alg k)
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 3 × Vec k (3+2)))
      (R : Vec (Alg k) 8 ≃ₗ[Alg k] (Vec (Alg k) 3 × Vec (Alg k) (3+2))),
      (∀ v, R (extendVec ι v) = (extendVec ι (e v).1,extendVec ι (e v).2)) ∧
      (∀ a, R.symm (a,0) ∈ baseSpace I) ∧
      ∀ v, back (R v).2 = (0 : Vec (Alg k) 2) ↔ v ∈ baseSpace B := by
  classical
  intro ι
  let K := Alg k
  obtain ⟨r,S,sr,br⟩ := endpointRationalBlock_frames B rb (s := 2) rfl
  obtain ⟨u,T,tu,iu⟩ := endpointRationalBlock_frames I ri (s := 5) rfl
  have rational {m s : ℕ} (W : Submodule k (Vec k 8))
      (e : Vec k 8 ≃ₗ[k] (Vec k m × Vec k s)) (R : Vec K 8 ≃ₗ[K] (Vec K m × Vec K s))
      (over : ∀ v, R (extendVec ι v) = (extendVec ι (e v).1,extendVec ι (e v).2))
      (which : ∀ v, (R v).2 = 0 ↔ v ∈ baseSpace W) (x : Vec k 8) : (e x).2 = 0 ↔ x ∈ W := by
    have eq : planeFieldPoints k (baseSpace W) = W := planeFieldPoints_extension _
    rw [←eq]
    change (e x).2 = 0 ↔ extendVec ι x ∈ baseSpace W
    rw [←which,over]
    constructor
    · intro zero
      ext i
      simp [zero,extendVec]
    · intro zero
      funext i
      exact (map_eq_zero ι).mp (congrFun zero i)
  have elem (a : Vec k 3) : u.symm (a,0) ∈ I :=
    (rational I u T tu iu _).1 (by rw [u.apply_symm_apply])
  obtain ⟨j,_,free,_⟩ := endpointContainingBlock_frame (f := 3) (h := 3) r u
    (fun a ↦ (rational B r S sr br _).2 (inc (elem a)))
  obtain ⟨J,jj⟩ := rationalEndpointFrame_scalarExtension j
  let e := assembleFlagFrame r j
  let R := assembleFlagFrame S J
  have over (v) : R (extendVec ι v) = (extendVec ι (e v).1,extendVec ι (e v).2) := by
    change ((J (S (extendVec ι v)).1).1,Fin.append (J (S (extendVec ι v)).1).2 (S (extendVec ι v)).2) =
      (extendVec ι (j (r v).1).1,extendVec ι (Fin.append (j (r v).1).2 (r v).2))
    rw [sr,jj,appendExtension]
  have eFree (a) : e.symm (a,0) = u.symm (a,0) := by
    change r.symm (j.symm (a,0),0) = _
    exact free a
  let A := R.symm.toLinearMap.comp (LinearMap.inl K (Vec K 3) (Vec K 5))
  have axes (i : Fin 3) : A (Pi.single i 1) ∈ baseSpace I := by
    let v := e.symm (Pi.single i 1,0)
    have emb : extendVec ι v = A (Pi.single i 1) := by
      apply R.injective
      change R (extendVec ι v) = R (R.symm (_,0))
      rw [R.apply_symm_apply,over,show e v = _ from e.apply_symm_apply _]
      exact Prod.ext (funext fun q ↦ by simp [extendVec,Pi.single_apply,apply_ite])
        (funext fun q ↦ by simp [extendVec])
    rw [←emb]
    exact Submodule.subset_span ⟨v,by dsimp [v]; rw [eFree]; exact elem _,rfl⟩
  refine ⟨e,R,over,fun a ↦ ?_,fun v ↦ ?_⟩
  · change A a ∈ _
    rw [←(Pi.basisFun K (Fin 3)).sum_repr a,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,Pi.basisFun_apply]
    exact (baseSpace I).smul_mem _ (axes i)
  · change back (Fin.append (J (S v).1).2 (S v).2) = (0 : Vec K 2) ↔ _
    rw [show back (Fin.append (J (S v).1).2 (S v).2) = (S v).2 from funext fun i ↦ Fin.append_right ..]
    exact br v

end DimensionGrowth
