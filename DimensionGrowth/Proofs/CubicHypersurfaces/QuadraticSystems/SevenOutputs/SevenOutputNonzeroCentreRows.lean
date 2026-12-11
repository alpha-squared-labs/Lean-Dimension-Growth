/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreComplexity
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The nonzero-centre part of the original paired sum for the complete
system of seven quadrics through a line. The exceptional parameters come
from the full endpoint incidence, whose total dimension is ten. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem nonzeroCentre_grid {k : Type} [Field k] {t f : ℕ}
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i)) (p : Vec k t) (v : Vec k f) :
    {s | geomGrid (twoEndpointFiber M (extendVec (algebraMap k (Alg k)) p)
      (extendVec (algebraMap k (Alg k)) v)) s ∧
      (back s 0+back s 1) • v+(back s 0*back s 1) • H.mapValue p≠0} =
    {s | geomGrid (nonzeroCentreEndpointFiber M (extendVec (algebraMap k (Alg k)) p)
      (extendVec (algebraMap k (Alg k)) v)) s} := by
  let φ := algebraMap k (Alg k)
  have output : M.mapValue (extendVec φ p)=extendVec φ (H.mapValue p) := by
    funext i
    change eval _ (M.outputs i)=φ (eval p (H.outputs i))
    rw [defn]
    exact (MvPolynomial.map_eval φ p _).symm
  ext s
  apply and_congr_right
  intro _
  change _ ↔ (φ (back s 0)+φ (back s 1)) • extendVec φ v+
    (φ (back s 0)*φ (back s 1)) • M.mapValue (extendVec φ p)≠0
  rw [output]
  simp only [ne_eq,funext_iff,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,extendVec,
    ←map_mul,←map_add,map_eq_zero]

/-- If every nonzero-centre fibre has dimension at most two, the
normalized transform loses at most one power of q on a codimension
f-4 locus in the original displacement and frequency coordinates. -/
theorem quaternary_finiteCentre_rows (f : ℕ) (four : 4≤f) :
    ∃ (C : ℝ) (B : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (F : Poly k (f+4)) (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4))
      (H : NormalForms k 4 f) (M : NormalForms (Alg k) 4 f),
      (∀ p v,dimAtMost (nonzeroCentreEndpointFiber M p v) 2) → (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun z : Vec k ((f+4)+(f+4)) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
        (fun h _ b r ↦ b*r*(b+r)≠0 ∧
          (b+r) • normalCovector e (back z)+(b*r) • H.mapValue (e h).2≠0)
        (front z) (back z)) [((f:ℝ)-1,0),(f,f-4)] B C := by
  obtain ⟨a,fibres⟩ := nonzeroCentreEndpointFiber_complexity 4 f
  obtain ⟨A,count⟩ := finiteFieldConstructible_count a 6
  obtain ⟨b,cover⟩ := largeFibreCover (4+f) 6 ((4+f)+6+(f+5)+1) 8 1
  let C := max 1 A
  let N := (f+4)+(f+4)
  let budget := N+b+1
  refine ⟨C,budget,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ F e H M uniform defn form ψ nt
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨Y,cy,dy,large⟩ := cover K _ (fullEndpointFamily_complexity M) (fullEndpointFamily_dimension M)
  let R := normalPair_twistFrame e
  let L := (R.toMatrix'.map φ).mulVecLin
  let head := LinearMap.funLeft K K (Fin.castAdd (f+4) : Fin (4+f) → Fin ((4+f)+(f+4)))
  let P := head.comp L
  have onto : Function.Surjective P := (LinearMap.funLeft_surjective_of_injective K K _
    (Fin.castAdd_injective _ _)).comp (geometricQuotient_surjective R.toLinearMap R.surjective)
  let U (r : ℝ × ℕ) : Set (Vec K N) := if r.1=(f:ℝ)-1 then Set.univ else P ⁻¹' Y
  refine ⟨U,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · let T : Chart K N := ⟨[],[]⟩
      have all : complexity (Set.univ : Set (Vec K N)) (N+1) :=
        ⟨Nat.le_add_right ..,[T],by simp,by simp [T,Chart.bounded],by simp [T,Chart.carrier]⟩
      have whole := all.enlarge (show N+1≤budget by dsimp [budget]; omega)
      exact ⟨by simpa [U] using whole,Or.inr ⟨Nat.zero_le _,by simp [U,affineDim_univ]⟩⟩
    · have neq : (f:ℝ)≠f-1 := by linarith
      have cod : codimAtLeast Y (f-4) := Or.inr ⟨by omega,(affineDim_le_of_dimAtMost dy).trans
        (by exact_mod_cast (show 8≤(4+f)-(f-4) by omega))⟩
      simpa only [U,ite_eq_right neq] using
        And.intro ((complexity_linearPullback P cy).enlarge (show N+b≤budget by dsimp [budget];omega))
          (codimAtLeast_surjectivePreimage P onto cod)
  intro u
  let p := (e (front u)).2
  let v := normalCovector e (back u)
  let z := Fin.append p v
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  let y := Fin.append (extendVec φ p) (extendVec φ v)
  let X := nonzeroCentreEndpointFiber M (extendVec φ p) (extendVec φ v)
  let test := fun b r : k ↦ (b+r) • v+(b*r) • H.mapValue p≠0
  let G := scalarPiece ψ F {x | H.mapValue (e x).2≠0}
    (fun _ _ b r ↦ b*r*(b+r)≠0 ∧ test b r) (front u) (back u)
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have hp : front z=p := funext (Fin.append_left p v)
  have hv : back z=v := funext (Fin.append_right p v)
  have amp (d : ℕ) (small : dimAtMost X d) : ‖G‖≤C*q^((f:ℝ)-2+(d:ℝ)) := by
    have size := (count k X d (fibres K M _ _) small).2
    have trace : ‖twoEndpointTraceOn H M ψ test z w‖≤C*q^d := by
      unfold twoEndpointTraceOn
      rw [hp,hv,show {s | geomGrid _ s ∧ test (back s 0) (back s 1)} =
        {s | geomGrid X s} from nonzeroCentre_grid H M defn p v]
      exact (endpointPhaseSum_le_card ψ _ _).trans (size.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le _)))
    unfold G
    rw [maskedEndpointPair_traceOn F e H M defn form ψ nt,norm_mul,norm_mul,norm_pow,norm_inv,
      norm_pow,Complex.norm_natCast]
    change q⁻¹^2*q^f*‖twoEndpointTraceOn H M ψ test z w‖≤_
    apply (mul_le_mul_of_nonneg_left trace (mul_nonneg (sq_nonneg _) (pow_nonneg qp.le _))).trans
    rw [Real.rpow_add qp,Real.rpow_sub qp,Real.rpow_natCast,Real.rpow_two,Real.rpow_natCast]
    exact le_of_eq (by field_simp)
  by_cases small : dimAtMost X 1
  · refine ⟨((f:ℝ)-1,0),by simp,by simp [U],?_⟩
    change ‖G‖≤C*q^((f:ℝ)-1)
    simpa only [Nat.cast_one,show (f:ℝ)-2+1=f-1 by ring] using amp 1 small
  refine ⟨(f,f-4),by simp,?_,?_⟩
  · have neq : (f:ℝ)≠f-1 := by linarith
    simp only [U,ite_eq_right neq,Set.mem_preimage]
    have proj : P (extendVec φ u)=y := by
      change head (L (extendVec φ u))=y
      rw [show L (extendVec φ u)=_ from geometricQuotient_extendVec R.toLinearMap u,
        show R.toLinearMap u=Fin.append z w from normalPair_twistFrame_apply e u]
      funext i
      change φ (Fin.append z w (Fin.castAdd (f+4) i))=y i
      rw [Fin.append_left]
      cases i using Fin.addCases <;> simp [y,z,extendVec,-Fin.natAdd_eq_addNat]
    rw [proj]
    apply large
    change ¬dimAtMost {s | Fin.append y s∈fullEndpointFamily M} (1:ℕ)
    rw [fullEndpointFamily_fibre,show front y=extendVec φ p from funext (Fin.append_left _ _),
      show back y=extendVec φ v from funext (Fin.append_right _ _)]
    intro low
    exact small (dimAtMost_subset (T:=fullEndpointFiber M (extendVec φ p) (extendVec φ v))
      (fun s (hs : s∈X) ↦ ⟨hs.1.1,hs.1.2.2.2⟩) low)
  · change ‖G‖≤C*q^(f:ℝ)
    simpa only [Nat.cast_ofNat,sub_add_cancel] using amp 2 (uniform _ _)

/-- Both amplitudes and the codimension-three support are uniform in
the field, the seven quadrics and the residual cubic. -/
theorem sevenOutput_nonzeroCentre_rows :
    ∃ (C : ℝ) (B : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (F : Poly k 11) (e : Vec k 11 ≃ₗ[k] (Vec k 7 × Vec k 4))
      (H : NormalForms k 4 7) (M : NormalForms (Alg k) 4 7),
      singleLine M.base → (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun z : Vec k (11+11) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
        (fun h _ b r ↦ b*r*(b+r)≠0 ∧
          (b+r) • normalCovector e (back z)+(b*r) • H.mapValue (e h).2≠0)
        (front z) (back z)) [(6,0),(7,3)] B C := by
  obtain ⟨C,B,pos,rows⟩ := quaternary_finiteCentre_rows 7 (by decide)
  refine ⟨C,B,pos,?_⟩
  intro k _ _ F e H M line defn form ψ nt
  simpa only [Nat.cast_ofNat,show (7:ℝ)-1=6 by norm_num,show (7:ℕ)-4=3 by decide] using
    rows k F e H M (sevenOutput_nonzeroCentre_dimension M line) defn form ψ nt

end DimensionGrowth
