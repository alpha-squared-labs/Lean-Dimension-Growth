/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedLinePhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum

/-! The matched scalar slice is invariant along its free line. Its sum
can therefore be computed using any original-field lift of that line,
including a lift with nonzero free coordinates. This retains both masks
and gives an exact linear Fourier condition for a singular lift. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k] [Fintype k] {n f m : ℕ}

def matched (U : Set (Vec k m)) (H : Vec k m → Vec k f) (p : Vec k m) (v : Vec k f)
    (keep : Vec k m → k → k → Prop) (b r : k) : Set (Vec k m) :=
  {x | ((x∈U ∧ x+p∈U) ∧ keep x b r) ∧ b • H x+r • H (x+p)= -v}

private theorem same_indicator {P : Prop} {d e : Decidable P} (a : ℂ) :
    @ite ℂ P d a 0=@ite ℂ P e a 0 := by rw [Subsingleton.elim d e]

omit [Fintype k] in
private theorem phase_free (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k m))
    (H : Vec k m → Vec k f) (G : Vec k m → k)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H x)+G x)
    (h l : Vec k n) (a : Vec k f) (x : Vec k m) (b r : k) :
    phase F h l b r (e.symm (a,x)) =
      dot (b • H x+r • H (x+(e h).2)+normalCovector e l) a+
        (b*G x+r*(dot (e h).1 (H (x+(e h).2))+G (x+(e h).2))+dot (tangentCovector e l) x) := by
  have shifted : e.symm (a,x)+h=e.symm (a+(e h).1,x+(e h).2) := by apply e.injective;rw [map_add,e.apply_symm_apply,e.apply_symm_apply];rfl
  rw [phase,shifted,form,form,endpoint_dualFrame]
  change _*(a ⬝ᵥ H x+_)+_*((a+(e h).1) ⬝ᵥ H (x+(e h).2)+_)+(normalCovector e l ⬝ᵥ a+tangentCovector e l ⬝ᵥ x)=
    (b • H x+r • H (x+(e h).2)+normalCovector e l) ⬝ᵥ a+
      (b*G x+r*((e h).1 ⬝ᵥ H (x+(e h).2)+G (x+(e h).2))+tangentCovector e l ⬝ᵥ x)
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (H x) a,dotProduct_comm (H (x+(e h).2)) a]
  ring

theorem reduced_trace (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k m))
    (H : Vec k m → Vec k f) (G : Vec k m → k) (U : Set (Vec k m))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H x)+G x)
    (h l : Vec k n) (ψ : AddChar k ℂ) (nt : ψ≠1) (keep : Vec k m → k → k → Prop) :
    scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ keep (e y).2 b r) h l=
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f * ∑ b : k,∑ r : k,
        phaseSum ψ (matched U H (e h).2 (normalCovector e l) keep b r) (fun x ↦ phase F h l b r (e.symm (0,x))) := by
  rw [normalPair_sumCoordinatesOnWhere F e U H G form ψ nt h l keep]
  unfold phaseSum
  simp only [phase_free F e H G form,show ∀ (a : Vec k f),dot a 0=0 from fun _ ↦ dotProduct_zero _,zero_add]
  apply congrArg (fun u : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*u)
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact same_indicator _

theorem slice_average (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k m))
    (H : Vec k m → Vec k f) (G : Vec k m → k) (U : Set (Vec k m))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H x)+G x)
    (h l g : Vec k n) (ψ : AddChar k ℂ) (keep : Vec k m → k → k → Prop) (b r : k) :
    let S := matched U H (e h).2 (normalCovector e l) keep b r
    (∀ x (t : k),x+t • (e g).2∈S ↔ x∈S) →
      (Fintype.card k:ℂ)*phaseSum ψ S (fun x ↦ phase F h l b r (e.symm (0,x)))=
        ∑ x∈Finset.univ.filter (·∈S),∑ t : k,ψ (phase F h l b r (e.symm (0,x)+t • g)) := by
  intro S stable
  let K (x : Vec k m) := if x∈S then ψ (phase F h l b r (e.symm (0,x))) else 0
  have orbit (x : Vec k m) (t : k) (hx : x∈S) :
      phase F h l b r (e.symm (0,x)+t • g)=phase F h l b r (e.symm (0,x+t • (e g).2)) := by
    let y := x+t • (e g).2
    have hit := (stable x t).mpr hx
    have zero : b • H y+r • H (y+(e h).2)+normalCovector e l=0 := add_eq_zero_iff_eq_neg.mpr hit.2
    have eq : e.symm (0,x)+t • g=e.symm (t • (e g).1,y) := by
      apply e.injective;rw [map_add,map_smul,e.apply_symm_apply,e.apply_symm_apply]
      exact Prod.ext (zero_add _) rfl
    rw [eq,phase_free F e H G form,phase_free F e H G form]
    change dot (b • H y+r • H (y+(e h).2)+normalCovector e l) (t • (e g).1)+_=
      dot (b • H y+r • H (y+(e h).2)+normalCovector e l) 0+_
    rw [zero,show dot (0:Vec k f) (t • (e g).1)=0 from zero_dotProduct _,show dot (0:Vec k f) 0=0 from zero_dotProduct _]
  have total : (Fintype.card k:ℂ)*(∑ x,K x)=∑ x : Vec k m,∑ t : k,K (x+t • (e g).2) := by
    rw [Finset.sum_comm]
    have move (t : k) : (∑ x : Vec k m,K (x+t • (e g).2))=∑ x,K x := Equiv.sum_comp (Equiv.addRight _) _
    simp_rw [move];simp
  change (Fintype.card k:ℂ)*(∑ x,K x)=_
  rw [total,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈S
  · simp only [K,stable,hx,ite_true,←orbit x _ hx]
  · simp [K,stable,hx]

/-- With a singular lift only the lines annihilated by their actual
first derivative contribute, including at the exceptional nonzero
centres. No absolute values occur before imposing this condition. -/
theorem singular_trace [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k m)) (H : Vec k m → Vec k f) (G : Vec k m → k) (U : Set (Vec k m))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H x)+G x) (h l g : Vec k n)
    (van : eval g F=0) (sing : gradientAt F g=0) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3)
    (keep : Vec k m → k → k → Prop)
    (stable : ∀ b r x (t : k),x+t • (e g).2∈matched U H (e h).2 (normalCovector e l) keep b r ↔
      x∈matched U H (e h).2 (normalCovector e l) keep b r) :
    scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ keep (e y).2 b r) h l=
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f * ∑ b : k,∑ r : k,
        phaseSum ψ {x∈matched U H (e h).2 (normalCovector e l) keep b r | linear F h l g b r (e.symm (0,x))=0}
          (fun x ↦ phase F h l b r (e.symm (0,x))) := by
  rw [reduced_trace F e H G U form h l ψ nt keep]
  apply congrArg (fun u : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*u)
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=k)) : (Fintype.card k:ℂ)≠0)
  rw [slice_average F e H G U form h l g ψ keep b r (stable b r)]
  have exactLine (x : Vec k m) := (line_sum F hom h l g b r (e.symm (0,x)) ψ nt odd p3).2.2
    (singular_coefficients F g van sing h b r (e.symm (0,x))).1 (singular_coefficients F g van sing h b r (e.symm (0,x))).2
  simp_rw [exactLine]
  rw [Finset.sum_filter,phaseSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.mem_ofPred_eq]
  by_cases hx : x∈matched U H (e h).2 (normalCovector e l) keep b r
  · by_cases lin : linear F h l g b r (e.symm (0,x))=0 <;> simp [hx,lin]
  · simp [hx]

end DimensionGrowth.PureMixedLine
