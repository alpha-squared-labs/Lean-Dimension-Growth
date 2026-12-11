/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointExtensionScalarTrace
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterFieldExtensions

/-! A geometric adapted frame and any marked parameter vector are defined
simultaneously over extensions of every positive multiple of a fixed degree. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne

variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)

omit [Fintype k] in
private theorem frame_of_axisImages {L : Type} [Field L] [Algebra k L] (j : L →ₐ[k] Alg k)
    (A : Fin n → Vec L f) (B : Fin n → Vec L t)
    (axes : ∀ i, E.frame (Pi.single i 1) = (extendVec j.toRingHom (A i),extendVec j.toRingHom (B i))) :
    ∃ e : Vec L n ≃ₗ[L] (Vec L f × Vec L t), ∀ x, E.frame (extendVec j.toRingHom x) =
      (extendVec j.toRingHom (e x).1,extendVec j.toRingHom (e x).2) := by
  classical
  let g : Vec L n →ₗ[L] (Vec L f × Vec L t) :=
    ∑ i : Fin n, (LinearMap.proj i : Vec L n →ₗ[L] L).smulRight (A i,B i)
  have image (x : Vec L n) : E.frame (extendVec j.toRingHom x) =
      (extendVec j.toRingHom (g x).1,extendVec j.toRingHom (g x).2) := by
    have base : extendVec j.toRingHom x = ∑ i, j (x i) • Pi.single i (1 : Alg k) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply,extendVec]
    rw [base,map_sum]
    simp_rw [map_smul,axes]
    ext i <;> simp [g,LinearMap.sum_apply,LinearMap.smulRight_apply,Finset.sum_apply,
      Prod.fst_sum,Prod.snd_sum,extendVec]
  have inj : Function.Injective g := by
    intro x y h
    have eq := E.frame.injective ((image x).trans ((h ▸ image y).symm))
    exact funext fun i ↦ j.injective (congrFun eq i)
  have dim := E.frame.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_fin_fun] at dim
  exact ⟨g.linearEquivOfInjective inj (by simpa only [Module.finrank_prod,Module.finrank_fin_fun] using dim),image⟩

/-- Along one splitting progression, the frame is compatible with the
chosen embedding and the marked geometric parameter has a rational lift
in the same extension. The degree may depend on both the frame and mark. -/
theorem exists_frameExtensions_throughParameter {p : ℕ} (z : Vec (Alg k) p) :
    ∃ m : ℕ, 0 < m ∧ ∀ r > 0, ∃ (F : TopWeightExtension k) (x : Vec F.carrier p)
      (e : Vec F.carrier n ≃ₗ[F.carrier] (Vec F.carrier f × Vec F.carrier t)),
      Module.finrank k F.carrier = m*r ∧ extendVec F.embedding.toRingHom x = z ∧
      ∀ y, E.frame (extendVec F.embedding.toRingHom y) =
        (extendVec F.embedding.toRingHom (e y).1,extendVec F.embedding.toRingHom (e y).2) := by
  classical
  let I := Fin p ⊕ (Fin n × (Fin f ⊕ Fin t))
  let c : I → Alg k := Sum.elim z fun u ↦ Sum.elim (E.frame (Pi.single u.1 1)).1
    (E.frame (Pi.single u.1 1)).2 u.2
  let idx := Fintype.equivFin I
  let marks := c ∘ idx.symm
  let K := parameterResidueField marks
  let coeff (i : I) : K := residueParameter marks (idx i)
  have read (i : I) : algebraMap K (Alg k) (coeff i) = c i := by
    change c (idx.symm (idx i)) = c i
    rw [Equiv.symm_apply_apply]
  obtain ⟨F,alg,tower,commutes,degree⟩ := topWeightExtensions_overDefinitionField k K
  refine ⟨Module.finrank k K,Module.finrank_pos,fun r hr ↦ ?_⟩
  let val (i : I) := algebraMap K (F r).carrier (coeff i)
  have valEq (i : I) : (F r).embedding (val i) = c i := (commutes r (coeff i)).trans (read i)
  let A i s := val (.inr (i,.inl s))
  let B i s := val (.inr (i,.inr s))
  have axes (i : Fin n) : E.frame (Pi.single i 1) =
      (extendVec (F r).embedding.toRingHom (A i),extendVec (F r).embedding.toRingHom (B i)) :=
    Prod.ext (funext fun s ↦ (valEq (.inr (i,.inl s))).symm)
      (funext fun s ↦ (valEq (.inr (i,.inr s))).symm)
  obtain ⟨e,compat⟩ := frame_of_axisImages E (F r).embedding A B axes
  refine ⟨F r,fun i ↦ val (.inl i),e,?_,funext (fun i ↦ valEq (.inl i)),compat⟩
  rw [←Module.finrank_mul_finrank k K (F r).carrier,degree r hr]

end DimensionGrowth.EndpointOrthogonality
