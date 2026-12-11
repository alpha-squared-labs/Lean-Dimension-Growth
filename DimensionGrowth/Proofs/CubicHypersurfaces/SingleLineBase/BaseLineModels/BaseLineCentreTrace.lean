/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOriginalPhase
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineJointFrequencies

/-! The masked two-scalar trace on the base plane in `Claim.descendedSingularPlane`. The summation
variables of the trace are the original first endpoint and the two
original (nonzero, nonopposite) scalars in the residue field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- The first endpoint and the two scalars with centre on the base plane
and nonzero actual outputs at both endpoints. -/
def baseLineCentreGrid (A : Vec k 7 →ₗ[k] Vec k 6) (p : Vec k 4) :
    Finset (Vec k 4 × (k × k)) :=
  Finset.univ.filter fun y ↦
    let x := y.1
    let b := y.2.1
    let r := y.2.2
    let T := x + (r/(b+r)) • p
    b*r*(b+r)≠0 ∧ T 0=0 ∧ T 1=0 ∧
      A (baseLineQuadraticValue x)≠0 ∧ A (baseLineQuadraticValue (x+p))≠0

/-- The residual trace after orthogonality in the six coefficient variables. -/
def baseLineCentreTrace (ψ : AddChar k ℂ) (G : Poly k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (p : Vec k 4) (c : Vec k 6) (l : Vec k 4) : ℂ :=
  ∑ y ∈ baseLineCentreGrid A p,
    ψ (y.2.1*eval y.1 G+y.2.2*(dot c (A (baseLineQuadraticValue (y.1+p)))+eval (y.1+p) G)+dot l y.1)

private def baseLineCentreParameters (k : Type) [Field k] [Fintype k] [DecidableEq k] :
    Finset (Vec k 2 × (k × k)) :=
  ((Finset.univ : Finset (Vec k 2)).erase 0) ×ˢ
    ((((Finset.univ : Finset k).erase 0).erase 1) ×ˢ ((Finset.univ : Finset k).erase 0))

private def centreForward (p : Vec k 4) (y : Vec k 4 × (k × k)) : Vec k 2 × (k × k) :=
  let σ := y.2.1+y.2.2
  let ρ := y.2.2/σ
  let T := y.1+ρ • p
  (![T 2,T 3],ρ,σ)

private def centreBackward (p : Vec k 4) (w : Vec k 2 × (k × k)) : Vec k 4 × (k × k) :=
  (baseLineCoordinates k w.1-w.2.1 • p,w.2.2*(1-w.2.1),w.2.2*w.2.1)

private theorem readCentreForward (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0)
    {y : Vec k 4 × (k × k)} (hy : y∈baseLineCentreGrid A p) :
    centreForward p y∈baseLineCentreParameters k ∧ centreBackward p (centreForward p y)=y := by
  rcases y with ⟨x,b,r⟩
  let σ := b+r
  let ρ := r/σ
  let T := x+ρ • p
  let z : Vec k 2 := ![T 2,T 3]
  change (x,b,r)∈Finset.univ.filter _ at hy
  obtain ⟨reg,t₀,t₁,hx,hp⟩ := (Finset.mem_filter.mp hy).2
  change T 0=0 at t₀
  change T 1=0 at t₁
  have reg' : b*r*(b+r)≠0 := reg
  have nσ : σ≠0 := right_ne_zero_of_mul reg'
  obtain ⟨nρ,n₁,eb,er,_,_⟩ := baseLine_originalEndpointPhase A (0 : Poly k 4) p base 0 0 b r reg' z
  have plane : baseLineCoordinates k z=T := by
    funext i
    fin_cases i
    · exact t₀.symm
    · exact t₁.symm
    · rfl
    · rfl
  have left : baseLineCoordinates k z-ρ • p=x := by rw [plane,show T=x+ρ • p from rfl,add_sub_cancel_right]
  have right : baseLineCoordinates k z+(1-ρ) • p=x+p := by rw [plane,sub_smul,one_smul]; dsimp [T]; abel
  have mask := baseLineQuotient_endpointMask A one p off base z ρ nρ n₁
  change (_≠0 ∧ _≠0) ↔ z≠0 at mask
  have nz := mask.mp ⟨left ▸ hx,right ▸ hp⟩
  constructor
  · change (z,ρ,σ)∈baseLineCentreParameters k
    simpa [baseLineCentreParameters] using (show z≠0 ∧ (ρ≠1 ∧ ρ≠0) ∧ σ≠0 from ⟨nz,⟨n₁,nρ⟩,nσ⟩)
  · exact Prod.ext left (Prod.ext eb.symm er.symm)

private theorem readCentreBackward (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0)
    {w : Vec k 2 × (k × k)} (hw : w∈baseLineCentreParameters k) :
    centreBackward p w∈baseLineCentreGrid A p ∧ centreForward p (centreBackward p w)=w := by
  rcases w with ⟨z,ρ,σ⟩
  have mem : z≠0 ∧ (ρ≠1 ∧ ρ≠0) ∧ σ≠0 := by simpa [baseLineCentreParameters] using hw
  obtain ⟨nz,⟨n₁,nρ⟩,nσ⟩ := mem
  let b := σ*(1-ρ)
  let r := σ*ρ
  let T := baseLineCoordinates k z
  let x := T-ρ • p
  have add : b+r=σ := by dsimp [b,r];ring
  have ratio : r/(b+r)=ρ := by rw [add]; dsimp [r]; field_simp
  have centre : x+ρ • p=T := sub_add_cancel _ _
  have regular : b*r*(b+r)≠0 := by
    rw [add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero nσ (sub_ne_zero.mpr n₁.symm)) (mul_ne_zero nσ nρ)) nσ
  have ⟨left,right⟩ := (baseLineQuotient_endpointMask A one p off base z ρ nρ n₁).mpr nz
  have last : T+(1-ρ) • p=x+p := by dsimp [x];rw [sub_smul,one_smul];abel
  constructor
  · apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change b*r*(b+r)≠0 ∧ (x+(r/(b+r)) • p) 0=0 ∧ (x+(r/(b+r)) • p) 1=0 ∧ _ ∧ _
    rw [ratio,centre]
    exact ⟨regular,rfl,rfl,left,last ▸ right⟩
  · change (![(x+(r/(b+r)) • p) 2,(x+(r/(b+r)) • p) 3],r/(b+r),b+r)=(z,ρ,σ)
    rw [ratio,centre,add]
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl

/-- Exact finite-field reindexing on the original endpoints. Every masked
term appears once and the same additive character occurs at both ends. -/
theorem baseLineCentreTrace_eq (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (G : Poly k 4) (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0)
    (c : Vec k 6) (l : Vec k 4) (ψ : AddChar k ℂ) :
    baseLineCentreTrace ψ G A p c l =
    ∑ z ∈ (Finset.univ : Finset (Vec k 2)).erase 0, ∑ ρ ∈ ((Finset.univ : Finset k).erase 0).erase 1,
      ∑ σ ∈ (Finset.univ : Finset k).erase 0, ψ (dot l (baseLineCoordinates k z-ρ • p) +
        σ*eval ![z 0,z 1,ρ] (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c)) := by
  let f (w : Vec k 2 × (k × k)) := ψ (dot l (baseLineCoordinates k w.1-w.2.1 • p)+
    w.2.2*eval ![w.1 0,w.1 1,w.2.1] (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c))
  have expand : (∑ w ∈ baseLineCentreParameters k,f w)=_ :=
    (Finset.sum_product ..).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_product ..)
  apply Eq.trans _ expand
  apply Finset.sum_bij' (fun y _ ↦ centreForward p y) (fun w _ ↦ centreBackward p w)
    (fun _ hy ↦ (readCentreForward A one p off base hy).1)
    (fun _ hw ↦ (readCentreBackward A one p off base hw).1)
    (fun _ hy ↦ (readCentreForward A one p off base hy).2)
    (fun _ hw ↦ (readCentreBackward A one p off base hw).2)
  rintro ⟨x,b,r⟩ hy
  let w := centreForward p (x,b,r)
  let z := w.1
  let ρ := r/(b+r)
  have left := congrArg Prod.fst (readCentreForward A one p off base hy).2
  change baseLineCoordinates k z-ρ • p=x at left
  have reg := (Finset.mem_filter.mp hy).2.1
  obtain ⟨_,_,_,_,_,eq⟩ := baseLine_originalEndpointPhase A G p base c l b r reg z
  change b*eval (baseLineCoordinates k z-ρ • p) G+
    r*(dot c (A (baseLineQuadraticValue (baseLineCoordinates k z-ρ • p+p)))+
      eval (baseLineCoordinates k z-ρ • p+p) G)+dot l (baseLineCoordinates k z-ρ • p)=_ at eq
  apply congrArg ψ
  change _=dot l (baseLineCoordinates k z-ρ • p)+(b+r)*
    eval ![z 0,z 1,ρ] (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c)
  rw [left] at eq ⊢
  exact eq

/-- The three free plane/ratio coordinates used in the nonzero-polynomial
bound are taken over the very same field as the original endpoints. -/
private def planeRatioEquiv (k : Type) [Field k] : (Vec k 2 × k) ≃ Vec k 3 where
  toFun w := ![w.1 0,w.1 1,w.2]
  invFun x := (baseLinePhasePlane k x,x 2)
  left_inv w := by
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  right_inv x := by funext i;fin_cases i <;> rfl

private theorem centreNonzeroSum (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6) (c : Vec k 6) (l : Vec k 4)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (nonzero : baseLineEndpointPhase G p Γ c≠0) :
    ‖∑ z ∈ (Finset.univ : Finset (Vec k 2)).erase 0, ∑ ρ ∈ ((Finset.univ : Finset k).erase 0).erase 1,
      ∑ σ ∈ (Finset.univ : Finset k).erase 0, ψ (dot l (baseLineCoordinates k z-ρ • p)+
        σ*eval ![z 0,z 1,ρ] (baseLineEndpointPhase G p Γ c))‖≤4*(Fintype.card k:ℝ)^3 := by
  let P := baseLineEndpointPhase G p Γ c
  let D := (Finset.univ : Finset k).erase 0
  let f (z : Vec k 2) (r : k) :=
    ∑ σ ∈ D,ψ (dot l (baseLineCoordinates k z-r • p)+σ*eval ![z 0,z 1,r] P)
  have bound := baseLineEndpointPhase_nonzeroSum G hom p Γ c l ψ nt nonzero
  rw [←(planeRatioEquiv k).sum_comp,Fintype.sum_prod_type] at bound
  have plane (z : Vec k 2) (r : k) : baseLinePhasePlane k (planeRatioEquiv k (z,r))=z := by
    funext i;fin_cases i <;> rfl
  have ratio (z : Vec k 2) (r : k) : (planeRatioEquiv k (z,r)) 2=r := rfl
  have left (z : Vec k 2) (r : k) :
      baseLineEndpointLeft p (planeRatioEquiv k (z,r))=baseLineCoordinates k z-r • p := by
    change baseLineCoordinates k (baseLinePhasePlane k (planeRatioEquiv k (z,r)))-(planeRatioEquiv k (z,r)) 2 • p=_
    rw [plane,ratio]
  simp only [plane,ratio,left] at bound
  have ratios : D.erase 1=Finset.univ.filter (fun r : k ↦ r≠0 ∧ r≠1) := by
    ext r; simp [D,and_comm]
  have eq : (∑ z ∈ (Finset.univ : Finset (Vec k 2)).erase 0,∑ r ∈ D.erase 1,f z r)=
      ∑ z : Vec k 2, ∑ r : k, if z≠0 ∧ r≠0 ∧ r≠1 then
        ψ (dot l (baseLineCoordinates k z-r • p)) *
          ∑ σ ∈ D,ψ (σ*eval (planeRatioEquiv k (z,r)) P) else 0 := by
    rw [←Finset.filter_ne',Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    rw [ratios,Finset.sum_filter]
    by_cases nz : z=0
    · simp [nz]
    rw [ite_eq_left nz]
    apply Finset.sum_congr rfl
    intro r _
    by_cases keep : r≠0 ∧ r≠1
    · simp [keep.1,keep.2,nz,f,AddChar.map_add_eq_mul,Finset.mul_sum,planeRatioEquiv]
    · simp [keep,nz]
  change ‖∑ z ∈ (Finset.univ : Finset (Vec k 2)).erase 0,∑ r ∈ D.erase 1,f z r‖≤_
  rw [eq]
  exact bound

/-- Every nonzero centre trace is at most q^4. On the complement of the
joint exceptional locus it has size at most 4q^3. After the q^4 from
the six coefficient variables and two scalar normalizations these are
the amplitude exponents 8 and 7 of the exceptional centre piece. -/
theorem baseLineCentreTrace_bounds (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (G : Poly k 4) (hom : G.IsHomogeneous 3) (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0)
    (base : A (baseLineQuadraticValue p)=0) (c : Vec k 6) (l : Vec k 4) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖baseLineCentreTrace ψ G A p c l‖≤(Fintype.card k:ℝ)^4 ∧
    ((baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c≠0 ∨ l 2≠0 ∨ l 3≠0 ∨ dot l p≠0) →
      ‖baseLineCentreTrace ψ G A p c l‖≤4*(Fintype.card k:ℝ)^3) := by
  rw [baseLineCentreTrace_eq A one G p off base]
  constructor
  · let f (w : Vec k 2 × (k × k)) := ψ (dot l (baseLineCoordinates k w.1-w.2.1 • p)+
      w.2.2*eval ![w.1 0,w.1 1,w.2.1] (baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c))
    have count := calc
      ‖∑ w ∈ baseLineCentreParameters k,f w‖ ≤ ∑ w ∈ baseLineCentreParameters k,‖f w‖ := norm_sum_le ..
      _ = ((baseLineCentreParameters k).card:ℝ) := by simp [f,AddChar.norm_apply]
      _ ≤ (Fintype.card (Vec k 2 × (k × k)):ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
      _ = (Fintype.card k:ℝ)^4 := by simp [Fintype.card_pi];ring
    simpa only [baseLineCentreParameters,Finset.sum_product,f] using count
  · intro outside
    by_cases zero : baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c=0
    · exact (baseLineEndpointPhase_zeroSum G p (A.comp (baseLineMixedMap p)) c zero l ψ nt
        (outside.resolve_left (not_not.mpr zero))).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤4) (by positivity))
    exact centreNonzeroSum G hom p (A.comp (baseLineMixedMap p)) c l ψ nt zero

end DimensionGrowth
