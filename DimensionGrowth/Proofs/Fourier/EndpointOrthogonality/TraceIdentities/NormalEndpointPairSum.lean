/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointStrata

/-! The two nonopposite scalars in a residue-field normal frame. The
equations used to count the surviving centres may have coefficients
in the algebraic closure. Both endpoints may have zero output. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}

private def scalarCentreEquiv : k × (k × Vec k t) ≃ Vec k (t+2) where
  toFun s := Fin.append s.2.2 ![s.1,s.2.1]
  invFun z := (back z 0,back z 1,front z)
  left_inv := by rintro ⟨b,r,x⟩; ext <;> simp [back,front]
  right_inv z := by
    have tail : (![back z 0,back z 1] : Vec k 2) = back z := by
      funext i; fin_cases i <;> rfl
    change Fin.append (front z) ![back z 0,back z 1] = z
    rw [tail]
    exact Fin.append_castAdd_natAdd

/-- Orthogonality in the free variables preserves both copies of an
arbitrary mask on the transverse coordinates. -/
theorem normalPair_sumCoordinatesOnWhere (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (U : Set (Vec k t))
    (H : Vec k t → Vec k f) (G : Vec k t → k)
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (h l : Vec k n) (keep : Vec k t → k → k → Prop)
    [∀ x b r, Decidable (keep x b r)] :
    let d := (e h).1
    let p := (e h).2
    let v := normalCovector e l
    let w := tangentCovector e l
    scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ keep (e y).2 b r) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f * (∑ b : k, ∑ r : k, ∑ x : Vec k t,
        if ((x∈U ∧ x+p∈U) ∧ keep x b r) ∧ b • H x+r • H (x+p)= -v then
          ψ (b*G x+r*(dot d (H (x+p))+G (x+p))+dot w x) else 0) := by
  classical
  intro d p v w
  let tail (b r : k) (x : Vec k t) := b*G x + r*(dot d (H (x+p))+G (x+p)) + dot w x
  let coeff (b r : k) (x : Vec k t) := b • H x + r • H (x+p)
  have shift (a : Vec k f) (x : Vec k t) : e.symm (a,x)+h=e.symm (a+d,x+p) := by
    apply e.injective
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
    rfl
  have lin (b r : k) (a : Vec k f) (x : Vec k t) :
      b*eval (e.symm (a,x)) F+r*eval (e.symm (a,x)+h) F+dot l (e.symm (a,x)) =
        dot (coeff b r x+v) a + tail b r x := by
    rw [shift,form,form,endpoint_dualFrame]
    change _*(a ⬝ᵥ H x + _) + _*((a+d) ⬝ᵥ H (x+p) + _) + (_+_) =
      (b • H x + r • H (x+p) + v) ⬝ᵥ a + _
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,tail,dotProduct_comm (H x) a,
      dotProduct_comm (H (x+p)) a]
    dsimp only [v,w,dot,dotProduct]
    ring
  have slice (b r : k) :
      phaseSum ψ {y : Vec k n | appendMask {s | (e s).2∈U} h y ∧ keep (e y).2 b r}
        (fun y ↦ b*eval y F+r*eval (y+h) F+dot l y) =
      (Fintype.card k : ℂ)^f * ∑ x : Vec k t,
        if ((x∈U ∧ x+p∈U) ∧ keep x b r) ∧ coeff b r x = -v then ψ (tail b r x) else 0 := by
    unfold phaseSum
    rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Set.mem_ofPred_eq,appendMask,map_add,LinearEquiv.coe_toEquiv,e.apply_symm_apply,Prod.snd_add]
    change (∑ a : Vec k f, if (x∈U ∧ x+p∈U) ∧ keep x b r then ψ (b*eval (e.symm (a,x)) F +
      r*eval (e.symm (a,x)+h) F + dot l (e.symm (a,x))) else 0) = _
    by_cases nb : (x∈U ∧ x+p∈U) ∧ keep x b r
    · simp only [ite_eq_left nb,lin,AddChar.map_add_eq_mul]
      rw [←Finset.sum_mul,sum_char_dot ψ nontriv]
      by_cases zero : coeff b r x = -v
      · rw [ite_eq_left (add_eq_zero_iff_eq_neg.mpr zero),ite_eq_left ⟨nb,zero⟩]
      · rw [ite_eq_right (mt add_eq_zero_iff_eq_neg.mp zero),ite_eq_right (fun h ↦ zero h.2),
          zero_mul,mul_zero]
    · have no : ¬(((x∈U ∧ x+p∈U) ∧ keep x b r) ∧ coeff b r x= -v) := fun both ↦ nb both.1
      simp only [ite_eq_right nb,ite_eq_right no,Finset.sum_const_zero,mul_zero]
  unfold scalarPiece
  simp_rw [slice,←Finset.mul_sum]
  rw [mul_assoc]

/-- Orthogonality in the free variables preserves both copies of an
arbitrary mask on the transverse coordinates. -/
theorem normalPair_sumCoordinatesOn (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (U : Set (Vec k t))
    (H : Vec k t → Vec k f) (G : Vec k t → k)
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (h l : Vec k n) :
    let d := (e h).1
    let p := (e h).2
    let v := normalCovector e l
    let w := tangentCovector e l
    scalarPiece ψ F {y | (e y).2∈U} (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f * (∑ b : k, ∑ r : k, ∑ x : Vec k t,
        if ((x∈U ∧ x+p∈U) ∧ b*r*(b+r)≠0) ∧ b • H x+r • H (x+p)= -v then
          ψ (b*G x+r*(dot d (H (x+p))+G (x+p))+dot w x) else 0) := by
  simpa only using normalPair_sumCoordinatesOnWhere F e U H G form ψ nontriv h l (fun _ b r ↦ b*r*(b+r)≠0)

/-- The scalar phase in a rational adapted frame, with both endpoints
in the full residue set. -/
theorem normalPair_sumCoordinates (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (H : Vec k t → Vec k f) (G : Vec k t → k)
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (h l : Vec k n) :
    let d := (e h).1
    let p := (e h).2
    let v := normalCovector e l
    let w := tangentCovector e l
    scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f * (∑ b : k, ∑ r : k, ∑ x : Vec k t,
        if b*r*(b+r)≠0 ∧ b • H x+r • H (x+p)= -v then
          ψ (b*G x+r*(dot d (H (x+p))+G (x+p))+dot w x) else 0) := by
  simpa using normalPair_sumCoordinatesOn F e Set.univ H G form ψ nontriv h l

/-- The exact reduced phase in the variables (x,b,r) on the full
endpoint fibre in the ground field. -/
theorem normalPair_exactOrthogonality (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (M : NormalForms (Alg k) t f) (H : Vec k t → Vec k f) (G : Vec k t → k)
    (output : ∀ x, extendVec (algebraMap k (Alg k)) (H x) = M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (form : ∀ a x, eval (e.symm (a,x)) F = dot a (H x)+G x)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (h l : Vec k n) :
    let ι := algebraMap k (Alg k)
    let S := fullEndpointFiber M (extendVec ι (e h).2) (extendVec ι (normalCovector e l))
    let g := fun z : Vec k (t+2) ↦ let x := front z; let p := (e h).2
      back z 0*G x+back z 1*(dot (e h).1 (H (x+p))+G (x+p))+dot (tangentCovector e l) x
    scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k : ℂ)⁻¹^2 * (Fintype.card k : ℂ)^f * phaseSum ψ {z | geomGrid S z} g := by
  classical
  intro ι S
  let d := (e h).1
  let p := (e h).2
  let v := normalCovector e l
  let w := tangentCovector e l
  let tail (b r : k) (x : Vec k t) := b*G x + r*(dot d (H (x+p))+G (x+p)) + dot w x
  let coeff (b r : k) (x : Vec k t) := b • H x + r • H (x+p)
  let g (z : Vec k (t+2)) := tail (back z 0) (back z 1) (front z)
  let pack := scalarCentreEquiv (k:=k) (t:=t)
  have mem (b r : k) (x : Vec k t) : geomGrid S (pack (b,r,x)) ↔ b*r*(b+r)≠0 ∧ coeff b r x = -v := by
    let z := pack (b,r,x)
    have frontEq : front (extendVec ι z) = extendVec ι x := by
      funext i; simp [z,pack,scalarCentreEquiv,extendVec,front]
    have backEq (i : Fin 2) : back (extendVec ι z) i = ι (![b,r] i) := by
      simp [z,pack,scalarCentreEquiv,extendVec,back]
    have sum : extendVec ι x + extendVec ι p = extendVec ι (x+p) := by ext; simp [extendVec]
    change _ ≠ 0 ∧ _ = _ ↔ _
    change back (extendVec ι z) 0 * back (extendVec ι z) 1 * (back (extendVec ι z) 0 + back (extendVec ι z) 1) ≠ 0 ∧
      back (extendVec ι z) 0 • M.mapValue (front (extendVec ι z)) +
        back (extendVec ι z) 1 • M.mapValue (front (extendVec ι z)+extendVec ι p) = -extendVec ι v ↔ _
    simp only [backEq,Matrix.cons_val_zero,Matrix.cons_val_one,←map_add,←map_mul,map_ne_zero,frontEq,sum]
    apply and_congr_right
    intro _
    have values (u) : M.mapValue (extendVec ι u) = extendVec ι (H u) := (output u).symm
    rw [values,values]
    simp only [funext_iff,coeff,extendVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,←map_mul,←map_add,
      ←map_neg,ι.injective.eq_iff]
  change scalarPiece _ _ _ _ _ _ = _*phaseSum ψ {z | geomGrid S z} g
  rw [normalPair_sumCoordinates F e H G form ψ nontriv h l]
  apply congrArg (fun a : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*a)
  unfold phaseSum
  rw [←pack.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.mem_ofPred_eq,mem]
  congr 2
  have head : front (Fin.append x ![b,r]) = x := funext (Fin.append_left x _)
  simp [g,pack,scalarCentreEquiv,head,back,tail,d,p,w]

/-- Orthogonality in the free coordinates leaves exactly one term for
each rational centre and pair of scalars in the full endpoint fibre. -/
theorem normalPair_orthogonality (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (M : NormalForms (Alg k) t f) (H : Vec k t → Vec k f) (G : Vec k t → k)
    (output : ∀ x, extendVec (algebraMap k (Alg k)) (H x) = M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (form : ∀ a x, eval (e.symm (a,x)) F = dot a (H x)+G x)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (h l : Vec k n) :
    let ι := algebraMap k (Alg k)
    let S := fullEndpointFiber M (extendVec ι (e h).2) (extendVec ι (normalCovector e l))
    ∃ g : Vec k (t+2) → k, scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k : ℂ)⁻¹^2 * (Fintype.card k : ℂ)^f * phaseSum ψ {z | geomGrid S z} g :=
  ⟨_,normalPair_exactOrthogonality F e M H G output form ψ nontriv h l⟩

end DimensionGrowth
