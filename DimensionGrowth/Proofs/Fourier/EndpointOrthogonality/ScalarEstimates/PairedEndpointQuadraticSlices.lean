/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The two nonopposite scalars on a ground-field block.
The displacement, both endpoint masks and the original frequency are
retained in the quadratic Gauss sums on its affine translates. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t m s : ℕ}

def pairedBlockPhase (F : Poly k n) (b r : k) (h l x : Vec k n) : k :=
  b*eval x F+r*eval (x+h) F+dot l x

theorem pairedBlockPhase_extend (F : Poly k n) (b r : k) (h l x : Vec k n) :
    let ι := algebraMap k (Alg k)
    ι (pairedBlockPhase F b r h l x)=pairedBlockPhase (geometric F) (ι b) (ι r)
      (extendVec ι h) (extendVec ι l) (extendVec ι x) := by
  intro ι
  have add : extendVec ι (x+h)=extendVec ι x+extendVec ι h := by ext; simp [extendVec]
  have ev (y) : ι (eval y F)=eval (extendVec ι y) (geometric F) := MvPolynomial.map_eval .. 
  have freq : ι (dot l x)=dot (extendVec ι l) (extendVec ι x) := endpoint_extendDot .. 
  simp only [pairedBlockPhase,map_add,map_mul,ev,add,freq]

/-- The pair of translated cubic polynomials on an affine block has
symmetric quadratic coefficients over the original field, including
when these coefficients have singular rank. -/
theorem pairedBlockPhase_quadraticModels (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s))
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) m × Vec (Alg k) s))
    (two : (2:k)≠0) (h l : Vec k n) :
    let ι := algebraMap k (Alg k)
    (∀ x,R (extendVec ι x)=(extendVec ι (e x).1,extendVec ι (e x).2)) →
    (∀ w,eval (R.symm (w,0)) (geometric E.F)=0) →
    ∃ (A : Vec k (s+2) → Mat k m) (D : Vec k (s+2) → Vec k m) (G : Vec k (s+2) → k),
      ∀ z,(A z).IsSymm ∧ ∀ w,pairedBlockPhase (geometric E.F) (ι (back z 0)) (ι (back z 1))
        (extendVec ι h) (extendVec ι l) (R.symm (w,extendVec ι (front z)))=
        quad ((A z).map ι) w+dot (extendVec ι (D z)) w+ι (G z) := by
  classical
  intro ι over zero
  obtain ⟨B,L,g,model⟩ := endpointCubicZeroBlock_models E e R two over zero
  let K := Alg k
  have one (z : Vec k (s+2)) : ∃ (C : Mat k m) (v : Vec k m) (a : k),C.IsSymm ∧
      ∀ w,pairedBlockPhase (geometric E.F) (ι (back z 0)) (ι (back z 1))
        (extendVec ι h) (extendVec ι l) (R.symm (w,extendVec ι (front z)))=
        quad (C.map ι) w+dot (extendVec ι v) w+ι a := by
    let x := front z
    let y := x+(e h).2
    let p := extendVec ι (e h).1
    let b := ι (back z 0)
    let r := ι (back z 1)
    let A₀ := (B x).map ι
    let A₁ := (B y).map ι
    let v₀ := extendVec ι (L x)
    let v₁ := extendVec ι (L y)
    let w₀ := normalCovector R (extendVec ι l)
    let w₁ := tangentCovector R (extendVec ι l)
    let C := b • A₀+r • A₁
    let v := b • v₀+r • (v₁+(2:K) • (A₁ *ᵥ p))+w₀
    let a := b*ι (g x)+r*(quad A₁ p+dot v₁ p+ι (g y))+dot w₁ (extendVec ι x)
    let P (w : Vec K m) := pairedBlockPhase (geometric E.F) b r (extendVec ι h) (extendVec ι l)
      (R.symm (w,extendVec ι x))
    have sc : C.IsSymm := (((model x).1.map ι).smul b).add (((model y).1.map ι).smul r)
    have shift (w) : R.symm (w,extendVec ι x)+extendVec ι h=R.symm (p+w,extendVec ι y) := by
      apply R.injective
      rw [map_add,R.apply_symm_apply,R.apply_symm_apply,over]
      apply Prod.ext (add_comm ..)
      funext i;exact (map_add ι _ _).symm
    have phase (w) : P w=quad C w+dot v w+a := by
      have diff := quadratic_difference A₁ ((model y).1.map ι) v₁ p w
      have val : quad A₁ (p+w)+dot v₁ (p+w)=quad A₁ w+dot v₁ w+
          (quad A₁ p+dot v₁ p)+dot ((2:K) • (A₁ *ᵥ p)) w := by linear_combination diff
      have quadSum : quad C w=b*quad A₀ w+r*quad A₁ w := by
        change w ⬝ᵥ ((b • A₀+r • A₁) *ᵥ w)=_
        rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,Matrix.smul_mulVec,
          dotProduct_smul,dotProduct_smul];rfl
      have linear : dot v w=b*dot v₀ w+r*(dot v₁ w+dot ((2:K) • (A₁ *ᵥ p)) w)+dot w₀ w := by
        change (b • v₀+r • (v₁+(2:K) • (A₁ *ᵥ p))+w₀) ⬝ᵥ w=_
        rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,add_dotProduct];rfl
      change b*eval (R.symm (w,extendVec ι x)) (geometric E.F)+
        r*eval (R.symm (w,extendVec ι x)+extendVec ι h) (geometric E.F)+
        dot (extendVec ι l) (R.symm (w,extendVec ι x))=_
      rw [shift,(model x).2,(model y).2,endpoint_dualFrame,quadSum,linear]
      change b*(quad A₀ w+dot v₀ w+ι (g x))+r*(quad A₁ (p+w)+dot v₁ (p+w)+ι (g y))+
        (dot w₀ w+dot w₁ (extendVec ι x))=_
      rw [val];dsimp only [a];ring
    let P₀ (w : Vec k m) := pairedBlockPhase E.F (back z 0) (back z 1) h l (e.symm (w,x))
    have desc (w) : ι (P₀ w)=quad C (extendVec ι w)+dot v (extendVec ι w)+a := by
      have emb : extendVec ι (e.symm (w,x))=R.symm (extendVec ι w,extendVec ι x) := by
        apply R.injective;rw [over,e.apply_symm_apply,R.apply_symm_apply]
      change ι (pairedBlockPhase E.F _ _ _ _ _)=_
      rw [pairedBlockPhase_extend,emb]
      exact phase _
    obtain ⟨C₀,v',a',symm,cm,vm,am⟩ := endpointQuadratic_coefficientsDescend ι two P₀ C v a sc desc
    exact ⟨C₀,v',a',symm,fun w ↦ cm ▸ vm ▸ am ▸ phase w⟩
  choose A D G symm values using one
  exact ⟨A,D,G,fun z ↦ ⟨symm z,values z⟩⟩

/-- Exact sum over the original finite field, with two independent
nonopposite scalars and both endpoint conditions on every summand. -/
theorem pairedEndpoint_quadraticTrace [Fintype k] (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s)) (ψ : AddChar k ℂ) (h l : Vec k n)
    (O : Set (Vec k (s+2))) (A : Vec k (s+2) → Mat k m) (D : Vec k (s+2) → Vec k m)
    (G : Vec k (s+2) → k)
    (active : ∀ z w,z∈O ↔ scalars true (back z 0) (back z 1) ∧
      geomGrid E.openSet (e.symm (w,front z)) ∧ geomGrid E.openSet (e.symm (w,front z)+h))
    (value : ∀ z∈O,∀ w,pairedBlockPhase E.F (back z 0) (back z 1) h l (e.symm (w,front z))=
      quad (A z) w+dot (D z) w+G z) :
    E.original ψ h l true=(Fintype.card k:ℂ)⁻¹^2*∑ z∈(Set.toFinite O).toFinset,
      ψ (G z)*phaseSum ψ Set.univ (fun w ↦ quad (A z) w+dot (D z) w) := by
  classical
  let pack := scalarCentreEquiv (k:=k) (t:=s)
  let gauss (z) := ψ (G z)*phaseSum ψ Set.univ (fun w ↦ quad (A z) w+dot (D z) w)
  have grid : ∑ z ∈ (Set.toFinite O).toFinset,gauss z=∑ z,if z∈O then gauss z else 0 := by
    rw [←Finset.sum_filter];apply Finset.sum_congr _ (fun _ _ ↦ rfl);ext;simp
  unfold Endpoint.original
  have norm : (Fintype.card k:ℂ)^(-2:ℤ)=(Fintype.card k:ℂ)⁻¹^2 := by
    rw [_root_.zpow_neg,zpow_ofNat,inv_pow]
  simp only [ite_true,true_implies,norm]
  apply congrArg (fun u : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*u)
  change _=∑ z∈(Set.toFinite O).toFinset,gauss z
  rw [grid,←pack.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  have first (x : Vec k s) : front (pack (b,r,x))=x := funext fun i ↦ Fin.append_left _ _ i
  have leftScalar (x : Vec k s) : back (pack (b,r,x)) 0=b := by simp [pack,scalarCentreEquiv,back]
  have rightScalar (x : Vec k s) : back (pack (b,r,x)) 1=r := by simp [pack,scalarCentreEquiv,back]
  have kept (x : Vec k s) (w : Vec k m) := by
    simpa only [first,leftScalar,rightScalar] using active (pack (b,r,x)) w
  by_cases sr : scalars true b r
  · rw [ite_eq_left sr]
    unfold phaseSum
    rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let z := pack (b,r,x)
    by_cases hz : z∈O
    · rw [ite_eq_left hz]
      simp only [gauss,phaseSum,Set.mem_univ,ite_true,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      have keep := ((kept x w).1 hz).2
      have keep' : e.symm.toEquiv (w,x)∈{y | extendVec (algebraMap k (Alg k)) y∈E.openSet ∧
          extendVec (algebraMap k (Alg k)) (y+h)∈E.openSet} := keep
      rw [ite_eq_left keep',←ψ.map_add_eq_mul]
      have eq := value z hz w
      rw [show front z=x from first x,show back z 0=b from leftScalar x,show back z 1=r from rightScalar x] at eq
      exact congrArg ψ (eq.trans (add_comm ..))
    · rw [ite_eq_right hz]
      apply Finset.sum_eq_zero
      intro w _
      exact ite_eq_right (fun hs ↦ hz ((kept x w).2 ⟨sr,hs⟩))
  · rw [ite_eq_right sr]
    symm
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hz ↦ sr ((kept x 0).1 hz).1)

end DimensionGrowth
