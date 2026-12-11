/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! For split six-output presentations with a rank-one mixed kernel,
the exceptional centre lies in a fixed output plane. Modulo that plane,
the matched frequency determines br/(b+r) for the two nonopposite scalars.
This gives a uniform bound even when the residual phase on the line is constant. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.PureMixedLine

variable {k : Type} [Field k] [Fintype k]

private theorem exceptional_outputPlane (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2) (nz : z≠0) (size : 2<Fintype.card k)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) :
    ∃ W : Submodule k (Vec k 6),finrank k W≤2 ∧
      ∀ x,binary (T.symm x)∈k ∙ u → M.mapValue x∈W := by
  obtain ⟨W,rk,outside⟩ := SixOutputMovingLevels.outputPlane A u z nz ker
  refine ⟨W,rk,fun x ray ↦ ?_⟩
  obtain ⟨y,rfl⟩ := T.surjective x
  rw [T.symm_apply_apply] at ray
  rw [vals]
  by_contra out
  let g := baseLineCoordinates k z
  have ng : g≠0 := by
    intro zero
    apply nz
    funext i
    fin_cases i
    · exact congrFun zero 2
    · exact congrFun zero 3
  let L (a : k) := y+a • g
  have inj : Function.Injective L := fun _ _ eq ↦ smul_left_injective k ng (add_left_cancel eq)
  have sub : Finset.univ.image L⊆{y,-y} := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    have same : A (baseLineQuadraticValue (L a))=A (baseLineQuadraticValue y) := by
      simpa [L,g] using SixOutputMovingLevels.parallelFibre_translate A u z ker y ray 1 a
    rcases outside y (L a) out same with eq | eq <;> simp [eq]
  have card := (Finset.card_le_card sub).trans Finset.card_le_two
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at card
  omega

omit [Fintype k] in
private theorem scalar_frequency (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (u : Vec k 2) (W : Submodule k (Vec k 6)) (plane : ∀ x,binary (T.symm x)∈k ∙ u → M.mapValue x∈W)
    {p x : Vec k 4} {v : Vec k 6} {b r : k}
    (hx : x∈matched {y | M.mapValue y≠0} M.mapValue p v (exceptional M T u p) b r) :
    (b*r/(b+r)) • W.mkQ (M.mapValue p)= -W.mkQ v := by
  have ns : b+r≠0 := right_ne_zero_of_mul hx.1.2.1
  have center := (Submodule.Quotient.mk_eq_zero W).mpr (plane _ hx.1.2.2.2)
  have eq := hx.2
  rw [pair_value M x p b r ns] at eq
  have scale : (b+r)*(r/(b+r))*(1-r/(b+r))=b*r/(b+r) := by field_simp;ring
  have proj := congrArg W.mkQ eq
  simpa only [map_add,map_smul,map_neg,Submodule.mkQ_apply,center,smul_zero,zero_add,scale] using proj

/-- For any subspace containing the outputs of all exceptional centres, a
nonzero class of the displacement output or of the normal frequency bounds
the trace by twice q^6. The support lies in the sum of that subspace
and the line through the displacement output. -/
theorem exceptional_offPlane_bound_on {n : ℕ} (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (W : Submodule k (Vec k 6)) (plane : ∀ x,binary (T.symm x)∈k ∙ u → M.mapValue x∈W) :
      ∀ (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4)),
      (∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,
      let v := normalCovector e l
      let y := M.mapValue (e h).2
      let value := scalarPiece ψ F {x | M.mapValue (e x).2≠0}
        (fun _ x b r ↦ exceptional M T u (e h).2 (e x).2 b r) h l
      (v∉W⊔(k ∙ y) → value=0) ∧ ((y∉W ∨ v∉W) → ‖value‖≤2*residueSize k^6) := by
  intro F e form ψ nt h l
  let p := (e h).2
  let v := normalCovector e l
  let U := {x | M.mapValue x≠0}
  let S := matched U M.mapValue p v (exceptional M T u p)
  let V (b r : k) := phaseSum ψ (S b r) (fun x ↦ phase F h l b r (e.symm (0,x)))
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have empty (b r : k) (none : ¬(S b r).Nonempty) : V b r=0 := by
    have eq := Set.not_nonempty_iff_eq_empty.mp none
    simp [V,eq,phaseSum]
  have trace := reduced_trace F e M.mapValue (fun x ↦ eval x M.residual) U form h l ψ nt (exceptional M T u p)
  change scalarPiece ψ F {x | (e x).2∈U} (fun _ x b r ↦ exceptional M T u p (e x).2 b r) h l =
    _ * ∑ b : k,∑ r : k,V b r at trace
  constructor
  · intro off
    have zero (b r : k) : V b r=0 := by
      apply empty b r
      rintro ⟨x,hx⟩
      apply off
      let c := b*r/(b+r)
      have freq := scalar_frequency M T u W plane hx
      have member : v+c • M.mapValue p∈W := by
        apply (Submodule.Quotient.mk_eq_zero W).mp
        change W.mkQ (v+c • M.mapValue p)=0
        rw [map_add,map_smul,show c • W.mkQ (M.mapValue p)=_ from freq,add_neg_cancel]
      let supW := W⊔(k ∙ M.mapValue p)
      have first : v+c • M.mapValue p∈supW := (show W≤supW from le_sup_left) member
      have second : c • M.mapValue p∈supW := supW.smul_mem _
        ((show k ∙ M.mapValue p≤supW from le_sup_right) (Submodule.mem_span_singleton_self _))
      simpa only [add_sub_cancel_right] using supW.sub_mem first second
    change scalarPiece ψ F {x | (e x).2∈U} (fun _ x b r ↦ exceptional M T u p (e x).2 b r) h l=0
    simp only [trace,zero,Finset.sum_const_zero,mul_zero]
  intro outside
  have one (b r s : k) (hr : (S b r).Nonempty) (hs : (S b s).Nonempty) : r=s := by
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,hy⟩ := hs
    have eq₁ := scalar_frequency M T u W plane hx
    have eq₂ := scalar_frequency M T u W plane hy
    have np : W.mkQ (M.mapValue p)≠0 := by
      intro zero
      have pv : M.mapValue p∈W := (Submodule.Quotient.mk_eq_zero W).mp zero
      rw [zero,smul_zero,zero_eq_neg] at eq₁
      exact outside.elim (· pv) (· ((Submodule.Quotient.mk_eq_zero W).mp eq₁))
    have coeff := smul_left_injective k np (eq₁.trans eq₂.symm)
    have nb := left_ne_zero_of_mul (left_ne_zero_of_mul hx.1.2.1)
    have nr := right_ne_zero_of_mul hx.1.2.1
    have ns := right_ne_zero_of_mul hy.1.2.1
    field_simp [nr,ns] at coeff
    apply mul_left_cancel₀ nb
    linear_combination coeff
  have slice (b r : k) : ‖V b r‖≤2*q := by
    apply (endpointPhaseSum_le_card ψ _ _).trans
    have cap := (exceptional_slices M T A u z vals ker p v b r).2
    have same : (Set.toFinite (S b r)).toFinset=Finset.univ.filter (·∈S b r) := by ext; simp [S]
    rw [Set.ncard_eq_toFinset_card,same]
    change (↑(Finset.univ.filter (·∈S b r)).card : ℝ)≤2*(Fintype.card k:ℝ)
    exact_mod_cast cap
  have inner (b : k) : ‖∑ r : k,V b r‖≤2*q := by
    by_cases hit : ∃ r,(S b r).Nonempty
    · obtain ⟨r,supported⟩ := hit
      rw [Finset.sum_eq_single r (fun s _ ne ↦ empty b s (fun hs ↦ ne (one b s r hs supported)))
        (by simp)]
      exact slice b r
    · have zero (r : k) := empty b r (fun hr ↦ hit ⟨r,hr⟩)
      simp [zero,pos.le]
  have whole : ‖∑ b : k,∑ r : k,V b r‖≤q*(2*q) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _b : k,2*q := Finset.sum_le_sum (fun b _ ↦ inner b)
      _ = _ := by simp [q,residueSize]
  change ‖scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ exceptional M T u p (e y).2 b r) h l‖≤2*q^6
  rw [trace,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^6*‖∑ b : k,∑ r : k,V b r‖≤2*q^6
  exact (mul_le_mul_of_nonneg_left whole (by positivity)).trans_eq (by field_simp)

/-- Away from simultaneous membership of the shift output and the
normal frequency in a fixed plane of dimension at most two, the original
masked exceptional nonzero-centre sum is bounded by 2q^6. The residual
cubic and tangent frequency are unrestricted. The sum vanishes outside
the span of this plane and the shift output. -/
theorem exceptional_offPlane_bound {n : ℕ} (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2) (nz : z≠0) (size : 2<Fintype.card k)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) :
    ∃ W : Submodule k (Vec k 6),finrank k W≤2 ∧
      ∀ (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4)),
      (∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,
      let v := normalCovector e l
      let y := M.mapValue (e h).2
      let value := scalarPiece ψ F {x | M.mapValue (e x).2≠0}
        (fun _ x b r ↦ exceptional M T u (e h).2 (e x).2 b r) h l
      (v∉W⊔(k ∙ y) → value=0) ∧ ((y∉W ∨ v∉W) → ‖value‖≤2*residueSize k^6) := by
  obtain ⟨W,rk,plane⟩ := exceptional_outputPlane M T A u z nz size vals ker
  exact ⟨W,rk,exceptional_offPlane_bound_on M T A u z vals ker W plane⟩

end DimensionGrowth.PureMixedLine
