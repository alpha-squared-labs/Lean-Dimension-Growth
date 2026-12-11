/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneTraceRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricQuotient
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPairOpenTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The rank-one quadric nonopposite scalar contribution in an arbitrary rational
coordinate frame for the standard four quadratic outputs. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (traceTable)

/-- The actual two-endpoint sum in the original displacement and frequency
coordinates, on every uniformly bounded descended sub-open of x≠0. -/
theorem nonoppositeScalarRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) (b₀ : ℕ) :
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
        (H : NormalForms k 4 4) (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3)
        (W : Set (Vec (Alg k) 4)),
      (∀ i,(normal G hom).outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      complexity W b₀ → (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈W ↔ x∈W) →
      (∀ x∈W,x 1≠0) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ scalarPiece ψ F {x | geomGrid W (e x).2} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y))
        traceTable b C := by
  obtain ⟨B,family⟩ := twoEndpointOpenTwists_size 4 4 b₀
  obtain ⟨C,b,p,pos,localRows⟩ := nonoppositeTraceRows A fourier trace betti B
  refine ⟨C,16+b,p,pos,?_⟩
  intro k _ _ high F e H G hom W defn form cx stable keep ψ nt
  let M := normal G hom
  let T := twoEndpointOpenTwists H M W
  have domain (y) (q) (h : q∈T.domain y) : q∈twoEndpointFiber M (front (n:=4) y) (back (m:=4) y) ∧
      front (n:=2) q 1≠0 ∧ (front (n:=2) q+front (n:=4) y) 1≠0 :=
    ⟨h.1,keep _ h.2.1,keep _ h.2.2⟩
  have outputValue (y q) : T.D y q=segreEndpointCoefficients M (front (n:=4) y) q := by
    apply (twoEndpointOutputPolynomials_eval (algebraMap k (Alg k)) H y q).trans
    exact congrArg (fun v ↦ Fin.append (back q 1 • v) (front q))
      (funext fun i ↦ congrArg (eval _) (defn i).symm)
  have nonzero (x) (h : x∈W) : M.mapValue x≠0 := by
    rw [normal_value]
    intro zero
    exact pow_ne_zero 2 (keep x h) (congrFun zero (1:Fin 4))
  have bounds := localRows k high G hom T ψ domain outputValue nt (family k H M W defn cx stable) rfl
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective bounds
  intro y
  rw [maskedEndpointPair_openTrace F e H M defn W nonzero form ψ nt]
  let z := Fin.append (e (front y)).2 (normalCovector e (back y))
  let w := Fin.append (e (front y)).1 (tangentCovector e (back y))
  rw [show L.toLinearMap y=Fin.append z w from normalPair_twistFrame_apply e y,
    show extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=_ from
      twoEndpointOpenTwists_trace H M W ψ z w]
  let q := (Fintype.card k:ℝ)
  have qp : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2*q^4*‖twoEndpointOpenTrace H M W ψ z w‖≤q^2*‖twoEndpointOpenTrace H M W ψ z w‖
  exact le_of_eq (congrArg (·*‖twoEndpointOpenTrace H M W ψ z w‖) (by field_simp : q⁻¹^2*q^4=q^2))

/-- A presentation of the rank-one quadric over the residue field supplies the single
deleted ground hyperplane, independently of the additive character. -/
theorem nonoppositeSplitRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8),presentation F → ∃ L : Vec k 8 →ₗ[k] k,L≠0 ∧
      ∀ ψ : AddChar k ℂ,ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ scalarPiece ψ F {x | L x≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y))
        traceTable b C := by
  obtain ⟨C,b,p,pos,bound⟩ := nonoppositeScalarRows A fourier trace betti 6
  refine ⟨C,b,p,pos,?_⟩
  intro k _ _ high F model
  obtain ⟨G,hom,T,sur,values⟩ := model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  let L := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 1).comp
    ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap)
  let W := {x : Vec (Alg k) 4 | x 1≠0}
  let chart : Chart (Alg k) 4 := ⟨[],[X 1]⟩
  have carrier : W=chart.carrier := by ext z;simp [W,chart,Chart.carrier]
  have size : complexity W 6 := carrier ▸ Chart.complexity_carrier (b:=1) (by simp [chart,Chart.bounded])
  have nz : L≠0 := by
    intro eq
    have v := LinearMap.congr_fun eq (e.symm (0,fun _ ↦ 1))
    change (e (e.symm _)).2 1=0 at v
    simp only [e.apply_symm_apply,one_ne_zero] at v
  refine ⟨L,nz,?_⟩
  intro ψ nt
  let H := normal G hom
  have form (a x) : eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
    have eq := values (e.symm (a,x))
    change _=dot (e (e.symm (a,x))).1 (H.mapValue (e (e.symm (a,x))).2)+eval (e (e.symm (a,x))).2 H.residual at eq
    simpa only [e.apply_symm_apply] using eq
  let Q := (0:Poly (Alg k) 4)
  have hQ : Q.IsHomogeneous 3 := isHomogeneous_zero _ _ _
  have defn (i) : (normal Q hQ).outputs i=geometric (H.outputs i) := by
    fin_cases i <;> simp [normal,forms,geometric,H]
  have result := bound k high F e H Q hQ W defn form size
    (fun σ x ↦ by change σ (x 1)≠0 ↔ x 1≠0;exact σ.map_ne_zero_iff) (fun _ h ↦ h) ψ nt
  have mask : {x : Vec k 8 | geomGrid W (e x).2}={x | L x≠0} := by
    ext x
    change algebraMap k (Alg k) ((e x).2 1)≠0 ↔ (e x).2 1≠0
    exact map_ne_zero _
  simpa only [mask] using result

end DimensionGrowth.SingleLineRankOneQuadric
