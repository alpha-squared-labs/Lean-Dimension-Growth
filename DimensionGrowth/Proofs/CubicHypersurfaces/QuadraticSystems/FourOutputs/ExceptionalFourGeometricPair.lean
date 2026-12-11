/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourFibreDimensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePairBounds

/-! Unconditional bounds for the actual paired transform of the `Claim.exceptionalFourOutputModel`
endpoint, including a geometric free plane and a ground-field mask. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ExceptionalFour

/-- The common zero set of the four quadratic outputs is the projective
line x=y=0 over every field. -/
theorem output_singleLine {k : Type} [Field k] (M : NormalForms k 4 4)
    (values : ∀ x,M.mapValue x=output x) : singleLine M.base := by
  let L : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.funLeft k k ![0,1]
  have onto : Function.Surjective L := fun y ↦
    ⟨![y 0,y 1,0,0],funext fun i ↦ by fin_cases i <;> rfl⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  refine ⟨L.ker,by omega,?_⟩
  ext p
  change M.mapValue p.rep=0 ↔ L p.rep=0
  rw [values]
  constructor
  · intro h
    have hx : p.rep 0^2=0 := congrFun h 0
    have hy : p.rep 1^2=0 := congrFun h 1
    exact funext fun i ↦ by fin_cases i <;>
      first | exact (pow_eq_zero_iff (by decide : 2≠0)).mp hx | exact (pow_eq_zero_iff (by decide : 2≠0)).mp hy
  · intro h
    have hx : p.rep 0=0 := congrFun h 0
    have hy : p.rep 1=0 := congrFun h 1
    funext i
    fin_cases i <;> simp [output,hx,hy]

theorem endpoint_pairDomain {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 4 4)
    (formsE : E.H=forms (Alg k)) (openY : ∀ x∈E.normalOpen,x 1≠0) (h l : Vec k n) :
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    (E.reduced h l true).domain 0⊆{q∈twoEndpointFiber (normal E.G E.cubic) p v |
      front (n:=2) q 1≠0 ∧ (front (n:=2) q+p) 1≠0} := by
  intro p v q member
  obtain ⟨scalar,left,right,rel⟩ := (pairedEndpoint_reduced_mem E h l q).mp member
  have nz (x) (inside : x∈E.normalOpen) : (normal E.G E.cubic).mapValue x≠0 := by
    rw [normal_value]
    exact fun eq ↦ pow_ne_zero 2 (openY x inside) (congrFun eq (1:Fin 4))
  change _ + _ + v=0 at rel
  simp only [formsE] at rel
  exact ⟨⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using scalar,nz _ left,nz _ right,
    add_eq_zero_iff_eq_neg.mp rel⟩,openY _ left,openY _ right⟩

/-- Finite-field cancellation and bounded point counting on the actual
Galois hull give q^(2+d) on every reduced fibre of dimension at most d. -/
theorem geometricPairByDimension (b d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 8 4 4),
      E.H=forms (Alg k) → complexity E.openSet b → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
      ∀ h l,dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(2+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨C,pos,estimate⟩ := singleLine_pairByDimension 4 b d (by decide)
  refine ⟨C,pos,?_⟩
  intro k _ _ E formsE mask ψ nt odd h l dim
  have ind : LinearIndependent (Alg k) E.H := formsE ▸ (normal E.G E.cubic).independent
  have values (x) : (endpointNormalForms E ind).mapValue x=output x :=
    funext fun i ↦ (congrArg (eval x) (congrFun formsE i)).trans (eval_forms x i)
  exact estimate k E ind (output_singleLine _ values) ψ h l nt odd mask dim

/-- Uniform q^5 ceiling on the original field for all displacements and
frequencies, with exact vanishing on an empty reduced fibre. -/
theorem geometricPairBound (b : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 8 4 4),
      E.H=forms (Alg k) → (∀ x∈E.normalOpen,x 1≠0) → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ h l,
      ‖E.original ψ h l true‖≤C*residueSize k^5 ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨C,pos,est⟩ := geometricPairByDimension b 3
  refine ⟨C,pos,?_⟩
  intro k _ _ E out active mask ψ nt odd h l
  let : NeZero (2:Alg k) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact est k E out mask ψ nt odd h l (dimAtMost_subset (endpoint_pairDomain E out active h l)
    ((masked_fibre_dimensions E.G E.cubic).1 _ _))

/-- For zero displacement, the translated y-centre is (b+r)y and
cannot vanish anywhere on the masked nonopposite domain. -/
theorem zeroDisplacementPairBound (b : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 8 4 4),
      E.H=forms (Alg k) → (∀ x∈E.normalOpen,x 1≠0) → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ l,‖E.original ψ 0 l true‖≤C*residueSize k^4 := by
  obtain ⟨C,pos,est⟩ := geometricPairByDimension b 2
  refine ⟨C,pos,?_⟩
  intro k _ _ E out active mask ψ nt odd l
  let : NeZero (2:Alg k) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  apply (est k E out mask ψ nt odd 0 l ?_).1
  let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
  apply dimAtMost_subset _ (nonzeroY_fibre_dimension E.G E.cubic 0 v)
  intro q hq
  have h := endpoint_pairDomain E out active 0 l hq
  have zero : extendVec (n:=8) (algebraMap k (Alg k)) 0=0 := funext fun _ ↦ map_zero _
  simp only [zero,map_zero,Prod.snd_zero,add_zero] at h
  refine ⟨h.1,?_⟩
  have scalar : back (m:=4) q 0 * back (m:=4) q 1 * (back (m:=4) q 0+back (m:=4) q 1)≠0 := h.1.1
  simpa only [smul_zero,add_zero,Pi.smul_apply,smul_eq_mul] using mul_ne_zero (right_ne_zero_of_mul scalar) h.2.1

end DimensionGrowth.ExceptionalFour
