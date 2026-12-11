/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRayFrequencyTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The full-height exceptional trace on the centre plane is supported
in codimension fourteen in the joint original displacement and Fourier
frequency. The ray coordinate varies throughout the construction. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The parameter order is (p,v,c,l), with dimensions 4,6,6,4.
Here p is a varying nonzero vector on the exceptional ray. -/
def baseLineJointExceptional (G : Poly k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (p₀ : Vec k 4) :
    Set (Vec k ((4+6)+(6+4))) := {w | ∃ a : k,a≠0 ∧
      (front w : Vec k (4+6))=Fin.append (a • p₀) (0:Vec k 6) ∧
      let c : Vec k 6 := front (back w : Vec k (6+4))
      let l : Vec k 4 := back (back w : Vec k (6+4))
      baseLineEndpointPhase G (a • p₀) (A.comp (baseLineMixedMap (a • p₀))) c=0 ∧
      l 2=0 ∧ l 3=0 ∧ dot l (a • p₀)=0}

/-- The exceptional set can be tested directly on the original
displacement coordinates, with no choice of its nonzero scalar multiple. -/
theorem baseLineJointExceptional_iff (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4) (p₀ : Vec k 4)
    (one : finrank k A.ker=1) (off : p₀ 0≠0 ∨ p₀ 1≠0) (base : A (baseLineQuadraticValue p₀)=0)
    (p : Vec k 4) (v c : Vec k 6) (l : Vec k 4) :
    Fin.append (Fin.append p v) (Fin.append c l)∈baseLineJointExceptional G A p₀ ↔
      (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ v=0 ∧
      baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c=0 ∧
      l 2=0 ∧ l 3=0 ∧ dot l p=0 := by
  let w := Fin.append (Fin.append p v) (Fin.append c l)
  have h : (front w : Vec k 10)=Fin.append p v := funext fun _ ↦ Fin.append_left ..
  have b : (back w : Vec k 10)=Fin.append c l := funext fun _ ↦ Fin.append_right ..
  have hc : (front (Fin.append c l) : Vec k 6)=c := funext fun _ ↦ Fin.append_left ..
  have hl : (back (Fin.append c l) : Vec k 4)=l := funext fun _ ↦ Fin.append_right ..
  change w∈baseLineJointExceptional G A p₀ ↔ _
  simp only [baseLineJointExceptional,Set.mem_ofPred_eq,h,b,hc,hl]
  constructor
  · rintro ⟨a,na,pair,zero,tests⟩
    have both := (Fin.appendEquiv (α:=k) 4 6).injective (show
      Fin.appendEquiv 4 6 (p,v)=Fin.appendEquiv 4 6 (a • p₀,0) from pair)
    have hp : p=a • p₀ := congrArg Prod.fst both
    have hv : v=0 := congrArg Prod.snd both
    rw [hp]
    exact ⟨off.imp (mul_ne_zero na) (mul_ne_zero na), (baseLineQuotient_zeroFibre A one p₀ off base _).mpr
      (Or.inr (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)),hv,zero,tests⟩
  · rintro ⟨active,killed,rfl,zero,tests⟩
    have ray := ((baseLineQuotient_zeroFibre A one p₀ off base p).mp killed).resolve_left
      (fun h ↦ active.elim (· h.1) (· h.2))
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ray
    have na : a≠0 := fun h ↦ active.elim (fun n ↦ n (by simp [h])) (fun n ↦ n (by simp [h]))
    exact ⟨a,na,rfl,zero,tests⟩

/-- A uniformly bounded constructible support of dimension at most six in
the twenty adapted parameters. The two evaluations of J and the three
tangent frequencies are imposed in the same five-dimensional fibre. -/
theorem baseLineJointExceptional_cover :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4) (p₀ : Vec k 4),finrank k A.ker=1 →
      G.IsHomogeneous 3 → (p₀ 0≠0 ∨ p₀ 1≠0) → A (baseLineQuadraticValue p₀)=0 →
      ∃ Y : Set (Vec k 20),complexity Y b ∧ dimAtMost Y 6 ∧ codimAtLeast Y 14 ∧
        baseLineJointExceptional G A p₀⊆Y := by
  obtain ⟨b,bounded⟩ := parametrizedImage_complexity 11 0 20 18 1
  refine ⟨b,?_⟩
  intro k _ _ A G p₀ one hom off base
  obtain ⟨ρ,nρ⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  obtain ⟨L,P,onto,deg,tests⟩ := baseLineRay_frequencyTests A one G hom p₀ off base ρ
    (fun zero ↦ nρ (by simp [zero])) (fun one ↦ nρ (by simp [one]))
  let X₀ := baseLineFrequencyGraph L P
  let h : Vec k 11 →ₗ[k] Vec k 10 := LinearMap.funLeft k k (Fin.castAdd 1)
  let s : Module.Dual k (Vec k 11) := LinearMap.proj ((0:Fin 1).natAdd 10)
  let pv := (splitEndpointCoordinates k 4 6).symm.toLinearMap.comp
    ((s.smulRight p₀).prod (0 : Vec k 11 →ₗ[k] Vec k 6))
  let J := (splitEndpointCoordinates k 10 10).symm.toLinearMap.comp (pv.prod h)
  let F (i : Fin 20) : Poly k (11+0) := functionalPolynomial ((LinearMap.proj i).comp J)
  let Y := parametrizedImage X₀ F
  have cx := bounded k X₀ F (baseLineFrequencyGraph_complexity L P deg)
    (fun i ↦ (functionalPolynomial_hom _).totalDegree_le)
  have dg := affineDim_le_of_dimAtMost (baseLineFrequencyGraph_dimension L onto P deg)
  have dim : dimAtMost Y 6 := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension X₀ F).trans
    (by simpa only [Nat.cast_zero,add_zero] using dg))
  refine ⟨Y,cx,dim,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=6) dim⟩,?_⟩
  rintro w ⟨a,na,ray,van,l₂,l₃,lp⟩
  let u : Vec k (6+4) := back w
  let c : Vec k 6 := front u
  let l : Vec k 4 := back u
  let z := Fin.append u (![a] : Vec k 1)
  have hu : Fin.append c l=u := Fin.append_castAdd_natAdd
  have tail : (back z : Vec k 1)=![a] := funext fun _ ↦ Fin.append_right ..
  have head : (front z : Vec k 10)=u := funext fun _ ↦ Fin.append_left ..
  have member : z∈X₀ := by
    change (back z 0 : k)≠0 ∧ (back z 0 : k) • L (front z)=_
    rw [tail,head]
    exact ⟨na,hu ▸ tests a c l na van l₂ l₃ lp⟩
  have value : J z=w := by
    change Fin.append (Fin.append ((back z 0 : k) • p₀) 0) (front z : Vec k 10)=w
    rw [tail,head,show (![a]:Vec k 1) 0=a from rfl,←ray]
    exact Fin.append_castAdd_natAdd
  refine ⟨z,member,0,?_⟩
  have noFree : Fin.append z (0 : Vec k 0)=z := funext fun i ↦ Fin.append_left ..
  funext i
  rw [noFree,show eval z (F i)=J z i from eval_functionalPolynomial _ _,value]

/-- Pullback to the original twenty displacement/frequency coordinates
of any normal presentation, with the complexity bound chosen before
the field, the coordinate frame, the extra point and the coefficients. -/
theorem baseLineJoint_originalFrequencyCover :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4) (p₀ : Vec k 4),finrank k A.ker=1 →
      G.IsHomogeneous 3 → (p₀ 0≠0 ∨ p₀ 1≠0) → A (baseLineQuadraticValue p₀)=0 →
      ∃ Y : Set (Vec k 20),complexity Y b ∧ codimAtLeast Y 14 ∧
        (normalPair_twistFrame e) ⁻¹' baseLineJointExceptional G A p₀⊆Y := by
  obtain ⟨b,cover⟩ := baseLineJointExceptional_cover
  refine ⟨20+b,?_⟩
  intro k _ _ e A G p₀ one hom off base
  obtain ⟨Y,cx,_,cod,inside⟩ := cover k A G p₀ one hom off base
  let J := normalPair_twistFrame e
  exact ⟨J ⁻¹' Y,complexity_linearPullback J.toLinearMap cx,
    codimAtLeast_surjectivePreimage J.toLinearMap J.surjective cod,Set.preimage_mono inside⟩

/-- In the actual ground-field Fourier grid at most O(q^6) joint
parameters lie on this exceptional stratum. The equations of the
cover and the adapted normal frame may be geometric. -/
theorem baseLineJoint_originalFiniteFieldCount :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (e : Vec (Alg k) 10 ≃ₗ[Alg k] (Vec (Alg k) 6 × Vec (Alg k) 4))
      (A : Vec (Alg k) 7 →ₗ[Alg k] Vec (Alg k) 6) (G : Poly (Alg k) 4) (p₀ : Vec (Alg k) 4),
      finrank (Alg k) A.ker=1 → G.IsHomogeneous 3 → (p₀ 0≠0 ∨ p₀ 1≠0) →
      A (baseLineQuadraticValue p₀)=0 →
      CardBound {w : Vec k 20 | geomGrid ((normalPair_twistFrame e) ⁻¹' baseLineJointExceptional G A p₀) w}
        (C*residueSize k^6) := by
  obtain ⟨b,cover⟩ := baseLineJoint_originalFrequencyCover
  obtain ⟨C,count⟩ := finiteFieldConstructible_count b 20
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ e A G p₀ one hom off base
  obtain ⟨Y,cx,cod,inside⟩ := cover (Alg k) e A G p₀ one hom off base
  have dim : dimAtMost Y (6:ℕ) := cod.elim Or.inl (fun h ↦ dimAtMost_of_affineDim_le _ h.2)
  apply ((count k Y 6 cx dim).subset (fun _ h ↦ inside h)).weaken
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by dsimp [residueSize];positivity)

end DimensionGrowth
