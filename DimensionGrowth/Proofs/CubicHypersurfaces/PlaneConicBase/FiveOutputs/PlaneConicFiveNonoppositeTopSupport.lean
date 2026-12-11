/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeFrequencies
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveZeroCentreSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary

/-! On a three-dimensional masked fibre the top scalar level costs
four frequency conditions off the special quadric level. At that level
there is an additional condition on the base parameters. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The top components at nonspecial quadric level span at least four frequency directions. -/
theorem planeConicFive_threefoldDirections {k : Type} [Field k] [NeZero (2:Alg k)] {n b : ℕ}
    (E : Endpoint k n 5 4) (A : Mat (Alg k) 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (size : complexity E.openSet b) (h l : Vec k n)
    (S : Set (Vec (Alg k) (4+2))) (inc : S⊆(E.reduced h l true).domain 0)
    (cx : ∃ b,complexity S b) (dim : affineDim S=3) :
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    let U := -(v 1)/(p 0)^2
    v 0+U*quad A (Fin.tail p)≠0 → ∀ T,topComponent S T 3 →
      4≤finrank (Alg k) (outputDirections (planeConicFiveEndpointCoefficients E h) T) := by
  intro p v U special T top
  let K := Alg k
  let R := planeConicFiveRegularCentre E h l
  let W := (S∩T) \ R
  have dense := minimalComponent_intersection_ideal S (vanishingIdeal K T) (topComponent_minimalPrime dim top)
  rw [top.1] at dense
  have full : affineDim (S∩T)=3 := by rw [affineDim,dense];exact top.2.2.1
  have big : 3≤affineDim W := by
    apply affineDim_ge_succ_of_not_dimAtMost (a:=2) W
    intro small
    have both := dimAtMost_union small (planeConicFive_nonoppositeRegularDimension E A out size h l)
    have sub : S∩T⊆W∪R := by
      intro z hz
      by_cases on : z∈R
      · exact Or.inr on
      · exact Or.inl ⟨hz,on⟩
    have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost both)
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (full ▸ cap)
  obtain ⟨s,cs⟩ := cx
  obtain ⟨d,rc⟩ := planeConicFive_regularCentreComplexity n b
  obtain ⟨a,cc⟩ := constructibleComplement_bound 6 d
  obtain ⟨c,tc⟩ := zeroLocus_complexity (vanishingIdeal K T)
  have bounded : ∃ s,complexity W s := ⟨_,(cs.inter (top.1 ▸ tc)).inter (cc K R (rc k E size h l))⟩
  let α := -(v 0+U*quad A (Fin.tail p))/U
  have chart (z) (hz : z∈W) := planeConicFive_nonoppositeZeroCentre E A out marked h l z (inc hz.1.1) hz.2
  obtain ⟨z,hz⟩ : W.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at big
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) big
  obtain ⟨px,nu,_,r,Y,nr,n1,_,qu⟩ := chart z hz
  have na : α≠0 := div_ne_zero (neg_ne_zero.mpr special) nu
  have live : quad A Y≠0 := qu ▸ mul_ne_zero (mul_ne_zero na nr) n1
  have normal := planeConicFive_zeroCentre_normalDirections p U α A ⟨Y,live⟩ px nu na W bounded big (fun q hq ↦ by
    obtain ⟨_,_,_,s,X,ns,_,eq,rel⟩ := chart q hq
    exact ⟨s,X,ns,eq,rel⟩)
  let D := planeConicFiveEndpointCoefficients E h
  let L := LinearMap.funLeft K K (Fin.natAdd 5 : Fin 4 → Fin (5+4))
  have below : outputDirections (front (m:=4) (n:=2)) W≤(outputDirections D T).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨D x-D y,Submodule.subset_span ⟨x,hx.1.2,y,hy.1.2,rfl⟩,?_⟩
    rw [map_sub]
    have read (q) : L (D q)=front (n:=2) q := funext (Fin.append_right _ _)
    rw [read,read]
  have ranks := (Submodule.finrank_mono below).trans (Submodule.finrank_map_le L _)
  rwa [normal,finrank_top,Module.finrank_fin_fun] at ranks

/-- At fixed geometric base parameters, constrain three free frequencies
at every full threefold scalar level and four when the centre has nonzero
quadric level. The domain can be any constructible subset of the two
retained endpoint masks. -/
theorem planeConicFive_nonoppositeThreefoldTop {k : Type} [Field k] [NeZero (2:Alg k)] {n b : ℕ}
    (E : Endpoint k n 5 4) (A : Mat (Alg k) 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (size : complexity E.openSet b) (h l : Vec k n)
    (S : Set (Vec (Alg k) (4+2))) (inc : S⊆(E.reduced h l true).domain 0)
    (cx : ∃ b,complexity S b) (dim : affineDim S=3) (P : Poly (Alg k) (4+2)) :
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    let U := -(v 1)/(p 0)^2
    let Z := {w : Vec (Alg k) (5+4) | ∃ c : Alg k,
      affineDim {z∈S | eval z P+dot w (planeConicFiveEndpointCoefficients E h z)=c}=3}
    codimAtLeast Z 3 ∧ (v 0+U*quad A (Fin.tail p)≠0 → codimAtLeast Z 4) := by
  intro p v U Z
  refine ⟨planeConicFive_nonoppositeTopFrequencies E A out marked h l S inc cx (e:=3) (by decide) dim P,?_⟩
  intro special
  apply planeConicFive_topLevel_of_span E h S (e:=3) (by decide) dim P
  exact planeConicFive_threefoldDirections E A out marked size h l S inc cx dim special

end DimensionGrowth
