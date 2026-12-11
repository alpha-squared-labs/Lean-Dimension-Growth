/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCentering
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The joint (2,3) Fourier coefficient used in the polar estimates in singular codimension at
least five. At frequency zero the main term has to be removed before applying the affine point
count. At a nonzero frequency Katz's exponent is determined by the singular dimension of its
section at infinity. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical

namespace DimensionGrowth

private theorem phaseSum_zeroFrequency {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (S : Set (Vec k m)) :
    phaseSum ψ S (dot 0) = (S.ncard : ℂ) := by
  let T := (Set.toFinite S).toFinset
  have eq : Finset.univ.filter (fun x : Vec k m ↦ x ∈ S) = T := by ext; simp [T]
  simp only [phaseSum,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,AddChar.map_zero_eq_one,
    Finset.sum_boole,eq]
  rw [Set.ncard_eq_toFinset_card S]

/-- For a prime field the zero-frequency error of the joint indicator is
at most C Q^((m+s)/2). Here s is the projective singular dimension bound
at infinity, including s=-1. The constant is uniform in both equations. -/
theorem polarSlice_zeroFrequency (marmon : Claim.affineCompleteIntersection) (m : ℕ) (hm : 2<m) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], Fintype.card k=ringChar k →
      ∀ (q f : Poly k m) (ψ : AddChar k ℂ) (s : ℤ), q.totalDegree=2 → f.totalDegree=3 →
        affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0} = ↑(m-2) →
        -1≤s → dimAtMost (singularCI ![atInfinity q,atInfinity f]) (s+1) →
        ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot 0) - (Fintype.card k : ℂ)^(m-2)‖ ≤
          C*residueSize k^(((m:ℝ)+s)/2) := by
  obtain ⟨C,count⟩ := marmon m 2 3 hm
  refine ⟨C,?_⟩
  intro k _ _ prime q f ψ s qdeg fdeg dim low sing
  let fs : Fin 2 → Poly k m := ![q,f]
  have top : (fun i ↦ atInfinity (fs i)) = ![atInfinity q,atInfinity f] := by
    funext i; fin_cases i <;> rfl
  have zeros {L : Type} [Field L] (Q F : Poly L m) :
      {x | ∀ i, eval x ((![Q,F] : Fin 2 → Poly L m) i)=0} = {x | eval x Q=0 ∧ eval x F=0} := by
    ext x; simp [Fin.forall_fin_two]
  have deg (i : Fin 2) : 1≤(fs i).totalDegree ∧ (fs i).totalDegree≤3 := by
    fin_cases i <;> simp [fs,qdeg,fdeg]
  have geom : affineDim {x | ∀ i, eval x (atInfinity (fs i))=0} = ↑(m-2) := by
    change affineDim {x | ∀ i, eval x ((fun j ↦ atInfinity (fs j)) i)=0} = _
    rw [top,zeros]
    exact dim
  have estimate := count k prime fs s deg geom (top ▸ sing) low
  change |(({x | ∀ i, eval x (fs i)=0} : Set (Vec k m)).ncard:ℝ) -
    residueSize k^(m-2)| ≤ C*residueSize k^(((m:ℝ)-2+2+s)/2) at estimate
  rw [show fs= ![q,f] from rfl,zeros,sub_add_cancel] at estimate
  rw [phaseSum_zeroFrequency]
  have normEq (a b : ℕ) (e : ℕ) :
      ‖(a:ℂ)-(b:ℂ)^e‖ = |(a:ℝ)-(b:ℝ)^e| := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_natCast] using
      (Complex.norm_real ((a:ℝ)-(b:ℝ)^e)).trans (Real.norm_eq_abs _)
  rw [normEq]
  exact estimate

/-- The three Katz exponents, in affine cone conventions. A singular
cone of dimension at most j in the hyperplane section contributes
Q^((m-2+j)/2) for a nonzero frequency. -/
theorem polarSlice_nonzeroFrequency {H : EtaleData} (katz : Claim.singularAtInfinity H)
    (m : ℕ) (hm : m=5 ∨ m=6) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (q f : Poly k m) (ψ : AddChar k ℂ) (v : Vec k m) (j : ℕ),
        q.totalDegree=2 → f.totalDegree=3 → ψ≠1 → v≠0 →
        let Q := atInfinity q
        let F := atInfinity f
        let L := geometric (linForm v)
        affineDim {x | eval x Q=0 ∧ eval x F=0} = ↑(m-2) →
        affineDim (homogeneousSection Q F L) = ↑(m-3) →
        dimAtMost (singularCI ![Q,F,L]) j →
        ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v)‖ ≤
          C*residueSize k^(((m:ℝ)-2+j)/2) := by
  obtain ⟨C,p,estimate⟩ := katz.1 m hm
  refine ⟨C,p,?_⟩
  intro k _ _ large q f ψ v j dq df nontriv nv Q F L dim sectionDim singular
  have opposite : {x | eval x F=0 ∧ eval x Q=0} = {x | eval x Q=0 ∧ eval x F=0} := by
    ext; exact and_comm
  have bound := estimate k large q f v ψ ((j:ℤ)-1) dq df nontriv nv (by omega)
    sectionDim (opposite ▸ dim) (by simpa only [sub_add_cancel] using singular)
  have exponent : ((m:ℝ)-1+((j:ℤ)-1:ℤ))/2 = ((m:ℝ)-2+j)/2 := by push_cast; ring
  simpa only [exponent] using bound

end DimensionGrowth
