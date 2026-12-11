/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneFrozenMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePairBounds

/-! Unconditional bounds for the actual paired transform of the mixed rank-one quadric
endpoint, including a geometric free plane and a ground-field mask. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric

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

theorem reduced_eq_geometricTwist {k : Type} [Field k] (E : Endpoint k 8 4 4)
    (outputs : E.H=forms (Alg k)) (mask : E.normalOpen⊆{x | x 1≠0}) (h l : Vec k 8) :
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true = (fixedTwists E).geometricTwist (twoEndpointResidualPolynomial (normal E.G E.cubic))
      (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro j u v w
  let z := Fin.append u.2 v
  let M := normal E.G E.cubic
  let T := fixedTwists E
  have p : front (n:=4) z=u.2 := funext (Fin.append_left u.2 v)
  have freq : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have domain : (E.reduced h l true).domain 0=T.domain z := by
    ext q
    change _ ↔ q ∈ twoEndpointFiber M (front z) (back z) ∧ front q∈E.normalOpen ∧ front q+front z∈E.normalOpen
    rw [p,freq]
    constructor
    · intro mem
      obtain ⟨_,left,right,_⟩ := (pairedEndpoint_reduced_mem E h l q).mp mem
      exact ⟨(endpoint_pairDomain E outputs (fun _ h ↦ mask h) h l mem).1,left,right⟩
    · rintro ⟨inc,left,right⟩
      apply (pairedEndpoint_reduced_mem E h l q).mpr
      refine ⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using inc.1,
        left,right,?_⟩
      unfold pairedEndpointCoefficient
      rw [outputs]
      exact add_eq_zero_iff_eq_neg.mpr inc.2.2.2
  have same (q) : (E.reduced h l true).value 0 q =
      (T.geometricTwist (twoEndpointResidualPolynomial M) z (Fin.append u.1 w)).value 0 q := by
    have residual := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z q
    simp only [MvPolynomial.map_id,p] at residual
    have read := fixedTwists_output E z q
    rw [p] at read
    change _ = eval (Fin.append z q) (twoEndpointResidualPolynomial M) + dot (Fin.append u.1 w) (T.D z q)
    rw [residual,read]
    have split (a b c d : Vec (Alg k) 4) : dot (Fin.append a b) (Fin.append c d)=dot a c+dot b d := by
      rw [dot,Fin.sum_univ_add (a:=4) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    change _ = _ + dot (Fin.append u.1 w) (Fin.append (back q 1 • M.mapValue (front q+u.2)) (front q))
    rw [split]
    change _ + _ + back q 1*dot u.1 (fun i ↦ eval (front q+u.2) (E.H i)) +
      dot (extendVec j l) (E.frame.symm (0,front q)) = _
    rw [outputs,endpoint_dualFrame]
    have scale : dot u.1 (back q 1 • M.mapValue (front q+u.2))=back q 1 * dot u.1 (M.mapValue (front q+u.2)) := dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0 + w ⬝ᵥ front q) = _
    rw [dotProduct_zero,zero_add]
    dsimp only [M,normal,NormalForms.mapValue,u,j,w]
    rw [add_assoc]
    rfl
  unfold Endpoint.reduced Twists.geometricTwist
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext same,rfl⟩

end DimensionGrowth.SingleLineRankOneQuadric
