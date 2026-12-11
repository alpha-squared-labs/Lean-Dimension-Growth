/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedLineTrace

/-! Over the original finite field each matched slice supported on
two complete parallel lines saves half a power when the phase is
nonconstant along each retained line. Both endpoint masks and both
scalar sums occur in the resulting bound. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k] [Fintype k] {n f m : ℕ}

theorem twoLine_card (S : Set (Vec k m)) (g c d : Vec k m)
    (cover : ∀ x∈S,∃ t : k,x=c+t • g ∨ x=d+t • g) :
    (Finset.univ.filter (·∈S)).card≤2*Fintype.card k := by
  let line (p : Vec k m) := Finset.univ.image (fun t : k ↦ p+t • g)
  have size (p : Vec k m) : (line p).card≤Fintype.card k := Finset.card_image_le.trans (by simp)
  have sub : Finset.univ.filter (·∈S)⊆line c∪line d := by
    intro x hx
    obtain ⟨t,h | h⟩ := cover x (Finset.mem_filter.mp hx).2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,h.symm⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by have := size c;have := size d;omega))

/-- A uniform bound on the original scalar piece. For a singular line
the hypothesis here is precisely nonvanishing of its actual derivative.
The full resonant contribution is retained separately by `singular_trace`. -/
theorem oscillatory_bound [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k m)) (H : Vec k m → Vec k f) (G : Vec k m → k) (U : Set (Vec k m))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H x)+G x) (h l g : Vec k n)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3)
    (keep : Vec k m → k → k → Prop) :
    let S := matched U H (e h).2 (normalCovector e l) keep
    (∀ b r x (t : k),x+t • (e g).2∈S b r ↔ x∈S b r) →
    (∀ b r,(Finset.univ.filter (·∈S b r)).card≤2*Fintype.card k) →
    (∀ b r x,x∈S b r → (b+r)*eval g F≠0 ∨ quadratic F h g b r (e.symm (0,x))≠0 ∨
      linear F h l g b r (e.symm (0,x))≠0) →
    ‖scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ keep (e y).2 b r) h l‖≤
      4*residueSize k^f*Real.sqrt (residueSize k) := by
  intro S stable size nonconstant
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let V (b r : k) := phaseSum ψ (S b r) (fun x ↦ phase F h l b r (e.symm (0,x)))
  have slice (b r : k) : ‖V b r‖≤4*Real.sqrt q := by
    apply le_of_mul_le_mul_left _ qp
    have tr := slice_average F e H G U form h l g ψ keep b r (stable b r)
    change (Fintype.card k:ℂ)*V b r=_ at tr
    rw [show q=‖(Fintype.card k:ℂ)‖ by simp [q,residueSize],←norm_mul,tr]
    apply (norm_sum_le ..).trans
    have each (x : Vec k m) (hx : x∈Finset.univ.filter (·∈S b r)) :
        ‖∑ t : k,ψ (phase F h l b r (e.symm (0,x)+t • g))‖≤2*Real.sqrt q := by
      obtain ⟨cubic,quad,lin⟩ := line_sum F hom h l g b r (e.symm (0,x)) ψ nt odd p3
      by_cases top : (b+r)*eval g F=0
      · by_cases second : quadratic F h g b r (e.symm (0,x))=0
        · have last := ((nonconstant b r x (Finset.mem_filter.mp hx).2).resolve_left (not_not.mpr top)).resolve_left (not_not.mpr second)
          rw [lin top second,ite_eq_right last,zero_mul,norm_zero]
          positivity
        · rw [quad top second]
          nlinarith [Real.sqrt_nonneg q]
      · exact cubic top
    calc
      _ ≤ ∑ _x∈Finset.univ.filter (·∈S b r),2*Real.sqrt q := Finset.sum_le_sum each
      _ ≤ (2*q)*(2*Real.sqrt q) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [q,residueSize]; exact_mod_cast size b r) (by positivity)
      _ = _ := by rw [Complex.norm_natCast];change _=q*(4*Real.sqrt q);ring
  have sumBound : ‖∑ b : k,∑ r : k,V b r‖≤q*(q*(4*Real.sqrt q)) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _b : k,q*(4*Real.sqrt q) := by
        apply Finset.sum_le_sum
        intro b _
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _r : k,4*Real.sqrt q := Finset.sum_le_sum (fun r _ ↦ slice b r)
          _ = _ := by simp [q,residueSize]
      _ = _ := by simp [q,residueSize]
  rw [reduced_trace F e H G U form h l ψ nt keep,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^f*‖∑ b : k,∑ r : k,V b r‖≤4*q^f*Real.sqrt q
  exact (mul_le_mul_of_nonneg_left sumBound (by positivity)).trans_eq (by field_simp)

end DimensionGrowth.PureMixedLine
