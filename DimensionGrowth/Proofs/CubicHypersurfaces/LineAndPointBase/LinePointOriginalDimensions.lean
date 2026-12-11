/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonoppositeGeometry
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointGaussBound
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointHighOutputDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Original-field dimension bounds for the complete `Claim.lineAndIsolatedPoints` pair, with the
geometric frame, arbitrary further endpoint deletions and both zero-output
boundary pieces. The Galois hull vanishes for five independent quadrics. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f n : ℕ}

theorem reducedDomain (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (h l : Vec k n) :
    let ι := algebraMap k (Alg k)
    (E.reduced h l true).domain 0=pairedDomain (endpointNormalForms E ind) E.normalOpen
      (E.frame (extendVec ι h)).2 (normalCovector E.frame (extendVec ι l)) := by
  intro ι
  ext x
  rw [pairedEndpoint_reduced_mem]
  change (_ ∧ _ ∧ _ ∧ _+_=0) ↔ ((_≠0 ∧ _ = -_) ∧ _ ∧ _)
  simp only [scalars,ite_true,mul_ne_zero_iff,and_assoc,add_eq_zero_iff_eq_neg]
  tauto

def largerPairs (M : NormalForms k 4 f) (O : Set (Vec k 4)) (d : ℕ) : Set (Vec k (4+f)) :=
  {z | ¬ dimAtMost (pairedDomain M O (front z) (back z)) d}

theorem largerPairs_complexity (f a d : ℕ) : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 f)
    (O : Set (Vec k 4)),complexity O a → complexity (largerPairs M O d) b := by
  let N := (4+f)+6
  let g := N+(f+5)+1
  let c := N+a
  let m := c+c+c*c
  obtain ⟨b,bound⟩ := largeFibreLocus_complexity (4+f) 6 (g+m+g*m) d
  refine ⟨b,?_⟩
  intro k _ _ M O co
  let x := LinearMap.funLeft k k (fun i : Fin 4 ↦ (i.castAdd 2).natAdd (4+f))
  let p := LinearMap.funLeft k k (fun i : Fin 4 ↦ (i.castAdd f).castAdd 6)
  let S (z : Vec k (4+f)) := pairedDomain M O (front z) (back z)
  have mask : joint S=fullEndpointFamily M ∩ (x ⁻¹' O ∩ (x+p) ⁻¹' O) := rfl
  have hb := bound k (joint S) (mask ▸ (fullEndpointFamily_complexity M).inter
    ((complexity_linearPullback x co).inter (complexity_linearPullback (x+p) co)))
  convert hb using 1
  ext z
  change (¬dimAtMost (S z) d) ↔ ¬dimAtMost {w | Fin.append z w∈joint S} d
  rw [show {w | Fin.append z w∈joint S}=S z by ext w;simp [joint,-Fin.natAdd_eq_addNat]]

/-- The full scalar pair on the original grid, with no requirement that
the normal coordinates or quadrics descend. At dimensions one to four
its counting bound is C q^(f−2+d), and an empty incidence gives zero. -/
theorem originalByDimension (f b d : ℕ) (many : 5≤f) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4),
      LinearIndependent (Alg k) E.H → ∀ (ψ : AddChar k ℂ) (h l : Vec k (f+4)),
      ψ≠1 → ringChar k≠2 → complexity E.openSet b → dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(f-2+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨C,pos,bound⟩ := quaternary_pairByDimension_of_hullZero f b d (by omega)
  refine ⟨C,pos,?_⟩
  intro k _ _ E ind ψ h l nt odd cx dim
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  have rank : endpointOutputValueRank E=f := by
    change finrank (Alg k) (Submodule.span (Alg k) (Set.range (endpointNormalForms E ind).mapValue))=f
    rw [normalQuadrics_spanValues,finrank_top,finrank_fin_fun]
  exact bound k E ind (endpointGaloisHull_zero_of_fiveOutputValues E two (by rwa [rank])) ψ h l nt odd cx dim

/-- The original (h,l) are mapped surjectively to their normal
displacement and first frequency, preserving all three exceptional costs. -/
theorem originalDimensionStrata (rows : Claim.fourNormalRows) (f a d : ℕ) (many : 5≤f) (d0 : 1≤d) (d3 : d≤3) :
    ∃ (C : ℝ) (b : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] (E : Endpoint k (f+4) f 4)
      (ind : LinearIndependent (Alg k) E.H),let M := endpointNormalForms E ind
      M.genericallyFinite → ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a →
      ∃ S : Set (Vec (Alg k) ((f+4)+(f+4))),complexity S b ∧
        codimAtLeast S (if d=1 then f-4 else if d=2 then f-1 else f+3) ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l : Vec k (f+4),¬geomGrid S (Fin.append h l) →
        ‖E.original ψ h l true‖≤C*residueSize k^(f-2+d) := by
  obtain ⟨C,pos,num⟩ := originalByDimension f a d many
  obtain ⟨b,size⟩ := largerPairs_complexity f a d
  refine ⟨C,(f+4)+(f+4)+b,pos,?_⟩
  intro k _ _ _ E ind M gen U two line fin pts off cx normal
  let K := Alg k
  let T := largerPairs M E.normalOpen d
  let L := normalPair_twistFrame E.frame
  let head : Vec K ((4+f)+(f+4)) →ₗ[K] Vec K (4+f) := LinearMap.funLeft K K (Fin.castAdd (f+4))
  let P := head.comp L.toLinearMap
  have sur : Function.Surjective P := by
    have onto : Function.Surjective head := fun y ↦ ⟨Fin.append y (0:Vec K (f+4)),funext (Fin.append_left _ _)⟩
    exact onto.comp L.surjective
  have lower := ordinaryGeometry rows M many gen U two line fin pts E.normalOpen off
  have four := fourfoldGeometry M many U two line fin pts E.normalOpen off
  have cost : codimAtLeast T (if d=1 then f-4 else if d=2 then f-1 else f+3) := by
    have high {z} (hz : z∈T) := affineDim_ge_succ_of_not_dimAtMost (a:=d) (pairedDomain M E.normalOpen (front z) (back z)) hz
    interval_cases d
    · exact codim_subset (fun _ h ↦ high h) lower.1 le_rfl
    · exact codim_subset (fun _ h ↦ high h) lower.2 le_rfl
    · exact codim_subset (fun _ h ↦ high h) four.2.1 le_rfl
  refine ⟨P ⁻¹' T,complexity_linearPullback P (size K M E.normalOpen normal),codimAtLeast_surjectivePreimage P sur cost,?_⟩
  intro ψ nt h l avoid
  let ι := algebraMap k K
  let y := extendVec ι (Fin.append h l)
  let u := E.frame (extendVec ι h)
  let v := normalCovector E.frame (extendVec ι l)
  let w := tangentCovector E.frame (extendVec ι l)
  have split : y=Fin.append (extendVec ι h) (extendVec ι l) := by
    funext j
    cases j using Fin.addCases <;> simp only [y,extendVec,Fin.append_left,Fin.append_right]
  have coords : L y=Fin.append (Fin.append u.2 v) (Fin.append u.1 w) := by
    change normalPair_twistFrame E.frame y=_
    rw [split,normalPair_twistFrame_apply,show front (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι h from
      funext (Fin.append_left _ _),show back (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι l from
      funext (Fin.append_right _ _)]
  have base : P y=Fin.append u.2 v := by change front (n:=f+4) (L y)=_;rw [coords];exact funext (Fin.append_left _ _)
  have small : dimAtMost (pairedDomain M E.normalOpen u.2 v) d := by
    by_contra bad
    apply avoid
    change P y∈T
    rw [base]
    change ¬dimAtMost (pairedDomain M E.normalOpen (front (Fin.append u.2 v)) (back (Fin.append u.2 v))) d
    simpa only [show front (Fin.append u.2 v)=u.2 from funext (Fin.append_left _ _),
      show back (Fin.append u.2 v)=v from funext (Fin.append_right _ _)] using bad
  have odd : ringChar k≠2 := by
    intro eq
    have hz : (2:k)=0 := by simpa only [eq,Nat.cast_ofNat] using ringChar.Nat.cast_ringChar (R:=k)
    exact (NeZero.ne (2:K)) (by simpa only [map_ofNat,map_zero] using congrArg ι hz)
  exact (num k E ind ψ h l nt odd cx (reducedDomain E ind h l ▸ small)).1

end DimensionGrowth.LinePoint
