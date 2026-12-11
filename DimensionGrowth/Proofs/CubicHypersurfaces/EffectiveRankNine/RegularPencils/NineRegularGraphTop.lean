/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseGeometry
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedPhaseGraphRank
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportComplexity
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformGraphSelectorCells
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCoordinateGraph
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection

/-! The top compact rank of a bounded untwisted regular phase can only
occur on a full-dimensional scalar level. The coordinate graph keeps
the original geometric parameter, including when the rational phase
has no polynomial representative on the affine closure. -/
public noncomputable section
open MvPolynomial Matrix Module
open DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] {p n : ℕ}

private def graphTwists (A : Phase k p n) : Twists k p (n+2) (n+2) where
  domain := (Deligne.phaseCoordinateGraph A).domain
  phase := X (((0:Fin 2).natAdd n).natAdd p)
  outputs i := X (i.natAdd p)

private theorem graphTwists_size (p n b : ℕ) : ∃ B,∀ (k : Type) [Field k] (A : Phase k p n),
    A.bounded b → A.definedOver → (graphTwists A).size B := by
  obtain ⟨B,size⟩ := polynomialTwists_size p (n+2) (n+2) (Fourier.signedGraphFormatBudget b) 1
  refine ⟨B,fun k _ A bound desc ↦ size k _ rfl ?_ (totalDegree_X ..).le (fun i ↦ (totalDegree_X ..).le) ?_⟩
  · have eq : joint (graphTwists A).domain=Fourier.jointSignedGraph A := by
      ext z
      rw [←show Fin.append (front (n:=n+2) z) (back (m:=p) z)=z from Fin.append_castAdd_natAdd]
      have pair (a : Vec (Alg k) p) (x : Vec (Alg k) (n+2)) :
          Fin.append a x ∈ Fourier.jointSignedGraph A ↔ x ∈(graphTwists A).domain a :=
        Set.ext_iff.mp (Fourier.jointSignedGraph_fibre A a) x
      rw [pair]
      simp only [joint,Set.mem_ofPred_eq,Fin.append_right,Fin.append_left]
    exact eq ▸ Fourier.boundedPhase_jointSignedGraph_complexity A bound
  · exact fun σ z x ↦ (Deligne.phaseCoordinateGraph_definedOver A desc σ z x).1

private theorem graphTwists_output (A : Phase k p n) (z : Vec (Alg k) p) (y : Vec (Alg k) (n+2)) :
    (graphTwists A).D z y=y := by
  funext i
  change eval _ (map _ (X _))=_
  rw [map_X,eval_X,Fin.append_right]

private theorem graphTwists_value (A : Phase k p n) (z : Vec (Alg k) p) (y : Vec (Alg k) (n+2)) :
    (graphTwists A).family.value (Fin.append z 0) y=back (m:=n) y 0 := by
  change eval (Fin.append (front _) y) (map _ (X _))+dot (back _) _=_
  rw [map_X,eval_X,Fin.append_right,show back (m:=p) (Fin.append z (0:Vec (Alg k) (n+2)))=0 from funext (Fin.append_right z 0)]
  simp [dot,back]

private theorem graphTwists_rank [Fintype k] (A : Phase k p n) {b : ℕ} (size : A.bounded b)
    (unit : ∀ z x, x∈A.domain z → A.unit z x=1) (z : Vec (Alg k) p) (odd : ringChar k≠2) (ψ : AddChar k ℂ) (i : ℕ) :
    referenceEtale.rank A ψ z i=referenceEtale.rank (graphTwists A).family ψ (Fin.append z 0) i := by
  let T := graphTwists A
  let G := graph (A.domain z) (A.value z) (A.unit z)
  have dom : T.family.domain (Fin.append z 0)=G := by
    change T.domain (front (Fin.append z (0:Vec (Alg k) (n+2))))=G
    rw [show front (Fin.append z (0:Vec (Alg k) (n+2)))=z from funext (Fin.append_left z 0)]
    rfl
  have cg := complexity_nullary (A.geometricFibre z) (A.geometricFibre_bounded size z)
  have nz := unit_nonzero (A.geometricFibre z) (A.geometricFibre_bounded size z)
  have rank := Fourier.boundedPhase_graphRank A size odd referenceEtaleGraphSeed geometricCoefficientEmbedding ψ z i
  refine rank.trans (Eq.symm ?_)
  have same {S H : Set (Vec (Alg k) (n+2))} (e : S=H) (cs : ∃ c, complexity S c) (ch : ∃ c, complexity H c)
      (ns : ∀ x∈S,eval x (coordinate 1)≠0) (nh : ∀ x∈H,eval x (coordinate 1)≠0) :
      geometricWeightedPolynomialCompactModule S (coordinate 0) (coordinate 1) cs ns odd geometricCoefficientEmbedding ψ i =
      geometricWeightedPolynomialCompactModule H (coordinate 0) (coordinate 1) ch nh odd geometricCoefficientEmbedding ψ i := by
    subst H
    rfl
  have r := ranks_of_representatives referenceEtaleSeed geometricCoefficientEmbedding T.family (Fin.append z 0)
    (coordinate 0) (coordinate 1) (fun x _ ↦ (eval_X _).trans (graphTwists_value A z x).symm)
    (fun x hx ↦ ?_) (dom ▸ ⟨_,cg⟩) (dom ▸ nz) odd ψ i
  · exact r.trans (congrArg (fun m : ModuleCat EllipticArtinSchreier.Coeff ↦ finrank EllipticArtinSchreier.Coeff m)
      (same dom _ _ _ _))
  · have h : x∈G := dom ▸ hx
    rw [coordinate,eval_X]
    change back (m:=n) x 1=eval _ (geometric (1 : Poly k (p+(n+2))))
    rw [geometric,map_one,map_one]
    exact (congrFun h.2 (1:Fin 2)).trans (unit z _ h.1)

private theorem graphDimension (A : Phase k p n) {b : ℕ} (size : A.bounded b) (z : Vec (Alg k) p) :
    affineDim ((graphTwists A).domain z)=affineDim (A.domain z) := by
  let G := graph (A.domain z) (A.value z) (A.unit z)
  let f := LinearMap.funLeft (Alg k) (Alg k) (Fin.castAdd 2 : Fin n → Fin (n+2))
  have eq : f '' G=A.domain z := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.1
    · intro hx
      exact ⟨_,section_mem _ _ _ _ hx,front_section ..⟩
  exact (dimension_le _ _ _ ⟨_,complexity_nullary (A.geometricFibre z) (A.geometricFibre_bounded size z)⟩).antisymm
    ((congrArg affineDim eq).symm ▸ linearImage_affineDim_le f G)

/-- On the simultaneous graph a nonzero top rank forces a full-dimensional
level of the actual phase coordinate, uniformly before choosing the field. -/
theorem graphTopLevel (p n b : ℕ) : ∃ p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (A : Phase k p n) (ψ : AddChar k ℂ), A.bounded b → A.definedOver → ψ≠1 →
    (∀ z x, x∈A.domain z → A.unit z x=1) → ∀ z (e : ℕ), 0<e → affineDim (A.domain z)=e →
    referenceEtale.rank A ψ z (2*e)≠0 →
    ∃ c : Alg k,affineDim {y∈graph (A.domain z) (A.value z) (A.unit z) | back (m:=n) y 0=c}=e := by
  obtain ⟨B,fmt⟩ := graphTwists_size p n b
  obtain ⟨a,top⟩ := geometricRanks_untwistedTopComponents referenceEtaleSeed geometricCoefficientEmbedding B
  refine ⟨max 2 a,fun k _ _ high A ψ size desc nt trivial z e pos dim live ↦ ?_⟩
  let T := graphTwists A
  have finite : T.finiteFibres := fun v y ↦ (Set.finite_singleton y).subset (fun x hx ↦ (graphTwists_output A v x) ▸ hx.2)
  have full := (graphDimension A size z).trans dim
  have liveT := (graphTwists_rank A size trivial z (ne_of_gt ((le_max_left ..).trans_lt high)) ψ (2*e)) ▸ live
  have detect := top k ((le_max_right ..).trans_lt high) p (n+2) (n+2) T ψ nt (fmt k A size desc) (fun _ ↦ rfl) finite z e full 0 liveT
  obtain ⟨c,level⟩ := (T.levelExceptions_iff z 0 full pos).mpr detect
  refine ⟨c,?_⟩
  have hd : T.family.domain (Fin.append z 0)=T.domain z :=
    congrArg T.domain (funext (Fin.append_left z (0:Vec (Alg k) (n+2))))
  simp only [hd,graphTwists_value,T] at level
  exact level

/-- Top rank in positive dimension forces one scalar value to have the
same dimension on the original integration domain. -/
theorem originalTopLevel (p n b : ℕ) : ∃ p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (A : Phase k p n) (ψ : AddChar k ℂ), A.bounded b → A.definedOver → ψ≠1 →
    (∀ z x, x∈A.domain z → A.unit z x=1) → ∀ z (e : ℕ), 0<e → affineDim (A.domain z)=e →
    referenceEtale.rank A ψ z (2*e)≠0 → ∃ c : Alg k,affineDim {x∈A.domain z | A.value z x=c}=e := by
  obtain ⟨p₀,top⟩ := graphTopLevel p n b
  refine ⟨p₀,fun k _ _ high A ψ size desc nt trivial z e pos dim live ↦ ?_⟩
  obtain ⟨c,level⟩ := top k high A ψ size desc nt trivial z e pos dim live
  let K := Alg k
  let S := {x∈A.domain z | A.value z x=c}
  let L := {y∈graph (A.domain z) (A.value z) (A.unit z) | back (m:=n) y 0=c}
  let F : Fin (n+2) → Poly K (n+0) := Fin.append (fun i ↦ X (i.castAdd 0)) ![C c,1]
  have inside : L⊆parametrizedImage (a:=0) S F := by
    rintro y ⟨hy,eq⟩
    let x := front (n:=2) y
    have val : A.value z x=c := (congrFun hy.2 (0:Fin 2)).symm.trans eq
    have ku : A.unit z x=1 := trivial z x hy.1
    refine ⟨x,⟨hy.1,val⟩,0,?_⟩
    funext i
    cases i using Fin.addCases with
    | left j => simp only [F,Fin.append_left,eval_X];rfl
    | right j =>
      dsimp only [F]
      rw [Fin.append_right]
      change eval _ (![C c,1] j)=back (m:=n) y j
      rw [show back (m:=n) y=![A.value z x,A.unit z x] from hy.2,val,ku]
      fin_cases j <;> simp
  have low : affineDim L≤affineDim S := (affineDim_mono inside).trans (by
    simpa only [Nat.cast_zero,add_zero] using parametrizedImage_dimension S F)
  exact ⟨c,((affineDim_mono (show S⊆A.domain z from fun _ hx ↦ hx.1)).trans_eq dim).antisymm (level ▸ low)⟩

end DimensionGrowth.NineRegular
