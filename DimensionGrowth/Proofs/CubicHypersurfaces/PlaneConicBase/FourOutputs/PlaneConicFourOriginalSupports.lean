/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericFourier
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude

/-! Common original-coordinate support tests for a projected plane conic
with generically finite output, including the rank-one marked double line. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier
variable {k : Type} [Field k]
local notation "Ω" => Alg k

/-- The projected expression and the excluded plane in the actual endpoint frame. -/
structure ProjectedFrame (E : Endpoint k 8 4 4) where
  independent : LinearIndependent Ω E.H
  generic : (endpointNormalForms E independent).genericallyFinite
  e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4
  J : Vec Ω 3 →ₗ[Ω] Vec Ω 4
  A : Mat Ω 3
  N : Matrix (Fin 4) (Fin 5) Ω
  symm : A.IsSymm
  positive : 1≤A.rank
  injective : Function.Injective J
  restriction : ∀ i,∃ s : Ω,∀ x,eval (J x) (E.H i)=s*quad A x
  projected : Function.Injective Nᵀ.mulVecLin
  axis : conicAxis N≠0
  outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x)
  plane : ∀ x,(e.symm x) 0=0 ↔ x∈J.range
  excluded : ∀ x∈E.normalOpen,(e.symm x) 0≠0

/-- Boundary comparison at the original pair and the original character. -/
def boundaryRankSupport [Fintype k] (H : EtaleData) (E : Endpoint k 8 4 4)
    (ind : LinearIndependent Ω E.H) (S T : Set (Vec Ω 16)) (ψ : AddChar k ℂ) : Prop :=
  ∀ y : Vec k (8+8),∀ i,4 ≤ i →
    let h := front (n:=8) y
    let l := back (m:=8) y
    let j := algebraMap k Ω
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    H.rank (E.reduced h l true) ψ 0 i≠0 →
      H.rank (LinePoint.retainedPhase (endpointNormalForms E ind) E (Fin.append u.2 v) (Fin.append u.1 w)) ψ 0 i≠0 ∨
        (i≤4 ∧ geomGrid S y) ∨ (i≤6 ∧ geomGrid T y)

def originalCut : Fin 6 → ℕ := ![3,4,5,6,7,8]
def originalRow (i : Fin 6) : ℝ × ℕ :=
  (2+(originalCut i:ℝ)/2,(![0,2,4,6,9,11] : Fin 6 → ℕ) i)

theorem originalRow_quarter (i : Fin 6) : 5*(originalRow i).1-(originalRow i).2≤19 := by
  fin_cases i <;> norm_num [originalRow,originalCut]

def originalSupports [Fintype k] (H : EtaleData) (E : Endpoint k 8 4 4)
    (ind : LinearIndependent Ω E.H) (ψ : AddChar k ℂ)
    (Q : Vec Ω 16 →ₗ[Ω] Vec Ω 8) (U : Set (Vec Ω 8)) (S T : Set (Vec Ω 16)) :
    Fin 6 → Set (Vec Ω 16) :=
  let M := endpointNormalForms E ind
  let L := normalPair_twistFrame E.frame
  let G (e i : ℕ) := L ⁻¹' LinePoint.geometricDegreeSupport H M E ψ e i
  let V := Q ⁻¹' U
  ![Set.univ,((G 2 4∪G 3 4)∪V)∪(S∪T),(G 3 5∪V)∪T,(G 3 6∪V)∪T,G 4 7,G 4 8]

/-- The six rows use the original sixteen shift and frequency coordinates.
The codimension-six fourfold base also covers the low degrees on a fourfold. -/
theorem originalSupports_bounded [Fintype k] (H : EtaleData) (E : Endpoint k 8 4 4)
    (ind : LinearIndependent Ω E.H) (ψ : AddChar k ℂ) {a b c : ℕ}
    (Q : Vec Ω 16 →ₗ[Ω] Vec Ω 8) (sur : Function.Surjective Q)
    (U : Set (Vec Ω 8)) (S T : Set (Vec Ω 16))
    (cu : complexity U b) (du : codimAtLeast U 6)
    (cs : complexity S c) (ds : codimAtLeast S 2) (ct : complexity T c) (dt : codimAtLeast T 6)
    (layers : ∀ j,let r := genericFourierRow j
      let Z := LinePoint.geometricDegreeSupport H (endpointNormalForms E ind) E ψ r.1 r.2.1
      complexity Z a ∧ codimAtLeast Z r.2.2) :
    ∀ i,let Z := originalSupports H E ind ψ Q U S T i
      complexity Z (64+2*a+b+2*c) ∧ codimAtLeast Z (originalRow i).2 := by
  let L := normalPair_twistFrame E.frame
  have bound (j) := And.intro (complexity_linearPullback L.toLinearMap (layers j).1)
    (codimAtLeast_surjectivePreimage L.toLinearMap L.surjective (layers j).2)
  have v := complexity_linearPullback Q cu
  have dv := codimAtLeast_surjectivePreimage Q sur du
  have weak {Z : Set (Vec Ω 16)} {r s : ℕ} (h : codimAtLeast Z r) (le : s≤r) := codim_subset Set.Subset.rfl h le
  intro i
  fin_cases i
  · let D : Chart Ω 16 := ⟨[],[]⟩
    exact ⟨⟨by omega,[D],by simp;omega,by simp [D,Chart.bounded],by simp [D,Chart.carrier,originalSupports]⟩,
      Or.inr ⟨by decide,by simp [originalRow,originalSupports,affineDim_univ]⟩⟩
  · exact ⟨(complexity_union_add (complexity_union_add (complexity_union_add (bound 0).1 (bound 1).1) v)
        (complexity_union_add cs ct)).enlarge (by omega),
      codimAtLeast_union (codimAtLeast_union (codimAtLeast_union (bound 0).2 (bound 1).2) (weak dv (by decide)))
        (codimAtLeast_union ds (weak dt (by decide)))⟩
  · exact ⟨(complexity_union_add (complexity_union_add (bound 2).1 v) ct).enlarge (by omega),
      codimAtLeast_union (codimAtLeast_union (bound 2).2 (weak dv (by decide))) (weak dt (by decide))⟩
  · exact ⟨(complexity_union_add (complexity_union_add (bound 3).1 v) ct).enlarge (by omega),
      codimAtLeast_union (codimAtLeast_union (bound 3).2 dv) dt⟩
  · exact ⟨(bound 5).1.enlarge (by omega),(bound 5).2⟩
  · exact ⟨(bound 6).1.enlarge (by omega),(bound 6).2⟩

/-- Degree bound on the retained phase in precisely the coordinates of
the original residue inputs. -/
theorem retainedRank_degree [Fintype k] [NeZero (2:Ω)] (base : EtaleData) (ι : Coeff →+* ℂ)
    (E : Endpoint k 8 4 4) (ind : LinearIndependent Ω E.H) {b : ℕ} (size : complexity E.openSet b)
    (odd : ringChar k≠2) (ψ : AddChar k ℂ) (h l : Vec k 8) (i : ℕ) (hi : 0 < i) :
    let M := endpointNormalForms E ind
    let j := algebraMap k Ω
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    let D := LinePoint.retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)
    dimAtMost D 4 →
    (base.withGeometricRanks ι).rank (LinePoint.retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 w)) ψ 0 i≠0 →
    ∃ e : ℕ,e≤4 ∧ i≤2*e ∧ affineDim D=e := by
  intro M j u v w D cap live
  have sizeD := retained_constructible E M size u.2 v
  rw [←LinePoint.originalOpenPhase E ind h l,geometricRanks_polynomial D (E.scalarSlicePolynomial h l 0) sizeD base odd ι ψ i] at live
  have degree (d : ℕ) (dim : dimAtMost D d) : i≤2*d := by
    by_contra! late
    have zero := geometricPolynomialCompactModule_above_dimension D (E.scalarSlicePolynomial h l 0) sizeD odd ι ψ dim late
    have := ModuleCat.isZero_iff_subsingleton.mp zero
    exact live finrank_zero_of_subsingleton
  rcases cap with empty|⟨e,ed,le⟩
  · have := degree 0 (Or.inl empty)
    omega
  exact ⟨e,by omega,degree e (Or.inr ⟨e,ed,le_rfl⟩),ed⟩

end DimensionGrowth.PlaneConicFour
