/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryExceptionalCut
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImagePoints
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Source-output pairs in a height range for the rational map defined
by the actual four ternary quadrics. One quadratic cutoff works for all
height ranges and all projective target fibres. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

def ternaryDirectionPairs {K : Type} [Field K] [NumberField K] (Q : Fin 4 → Poly K 3)
    (P : Poly K 3) (T J : ℝ) : Set (Point K 3 × Point K 4) :=
  {z | T≤z.1.mulHeight ∧ z.1.mulHeight≤2*T ∧ J≤z.2.mulHeight ∧ z.2.mulHeight≤2*J ∧
    z.1∈ternaryOutputFibre Q z.2 \ hypersurface P}

private theorem outputUnique {k : Type} [Field k] {Q : Fin 4 → Poly k 3} {t : Point k 3}
    {p q : Point k 4} (hp : t∈ternaryOutputFibre Q p) (hq : t∈ternaryOutputFibre Q q) : p=q := by
  obtain ⟨c,nc,eq⟩ := hp
  obtain ⟨a,na,eq'⟩ := hq
  let v (i : Fin 4) := eval t.rep (Q i)
  have nz : v≠0 := by
    change (fun i ↦ eval t.rep (Q i))≠0
    rw [eq]
    exact smul_ne_zero nc p.rep_ne_zero
  let y := Projectivization.mk k v nz
  have pz : y=p := ((Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨c,eq.symm⟩).trans p.mk_rep
  have qz : y=q := ((Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨a,eq'.symm⟩).trans q.mk_rep
  exact pz.symm.trans qz

private theorem allTernarySourcePoints (K : Type) [Field K] [NumberField K] :
    ∃ C> (0:ℝ),∀ T≥(1:ℝ),CardBound (atHeight (Set.univ : Set (Point K 3)) (2*T)) (C*T^3) := by
  obtain ⟨c,hc,count⟩ := linearSpacePoint_height_count K 3 2
  refine ⟨16*c,by positivity,?_⟩
  intro T big
  let U : Submodule K (Vec K 3) := ⊤
  have full : linearPoints U=Set.univ := by ext; simp [linearPoints,U]
  have bound := count U (by simp [U]) (2*T) (by linarith)
  rw [full] at bound
  refine bound.weaken ?_
  have plane : 1≤planeHeight U := Height.one_le_mulHeight _
  have side := div_le_self (by positivity : 0≤(2*T)^3) plane
  have lower : (2*T)^2≤(2*T)^3 := pow_le_pow_right₀ (by linarith : 1≤2*T) (by decide)
  calc
    _ ≤ c*((2*T)^3+(2*T)^3) := mul_le_mul_of_nonneg_left (add_le_add lower side) (by linarith)
    _ = _ := by ring

/-- Every range of projective source and output heights has at most
C_K min(T^3,J^{5/2}) different pairs outside one nonzero ternary quadric. -/
theorem fourTernary_directionPairCount (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ), ∀ (Q : Fin 4 → Poly K 3), (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∃ P : Poly K 3, P≠0 ∧ P.IsHomogeneous 2 ∧ P∈Submodule.span K (Set.range Q) ∧
      (∀ t : Vec K 3,(∀ i,eval t (Q i)=0) → eval t P=0) ∧ ∀ T J : ℝ,1≤T → 1≤J →
      CardBound (ternaryDirectionPairs Q P T J) (C*min (T^3) (J^(5/2:ℝ))) := by
  classical
  obtain ⟨a,pa,sources⟩ := allTernarySourcePoints K
  obtain ⟨b,pb,targets⟩ := fourTernary_outputPointCount pub quad K
  let C := max a (4*b)
  have ca : a≤C := le_max_left ..
  have cb : 4*b≤C := le_max_right ..
  refine ⟨C,pa.trans_le ca,?_⟩
  intro Q hom indep
  obtain ⟨P,nP,hP,inP,zeros,fibres⟩ := fourTernary_regularFibres_offQuadric Q hom indep
  refine ⟨P,nP,hP,inP,zeros,?_⟩
  intro T J hT hJ
  let Z := ternaryDirectionPairs Q P T J
  have source := sources T hT
  let bySource (t : atHeight (Set.univ : Set (Point K 3)) (2*T)) := {z : Point K 3 × Point K 4 | z∈Z ∧ z.1=t.val}
  have upperS : CardBound Z (a*T^3*1) := cardBound_of_set_cover source Z bySource
    (fun z hz ↦ ⟨⟨z.1,Set.mem_univ _,hz.2.1⟩,hz,rfl⟩) zero_le_one (fun t ↦ by
      have single : (bySource t).Subsingleton := by
        rintro ⟨x,p⟩ ⟨hx,e⟩ ⟨y,q⟩ ⟨hy,f⟩
        change x=t.val at e
        change y=t.val at f
        subst x y
        exact Prod.ext rfl (outputUnique hx.2.2.2.2.1 hy.2.2.2.2.1)
      exact ⟨single.finite,by exact_mod_cast (Set.ncard_le_one single.finite).mpr single⟩)
  have target := targets Q hom indep J hJ
  let byTarget (p : atHeight (ternaryQuadricOutputPoints Q) (2*J)) :=
    (fun t ↦ (t,p.val)) '' (ternaryOutputFibre Q p.val \ hypersurface P)
  have upperJ : CardBound Z (b*J^(5/2:ℝ)*4) := cardBound_of_set_cover target Z byTarget
    (fun z hz ↦ by
      obtain ⟨c,nc,e⟩ := hz.2.2.2.2.1
      exact ⟨⟨z.2,⟨z.1.rep,c,nc,e⟩,hz.2.2.2.1⟩,z.1,hz.2.2.2.2,rfl⟩) (by norm_num)
    (fun p ↦ by
      obtain ⟨fin,le⟩ := fibres p.val
      exact ⟨fin.image _,by exact_mod_cast (Set.ncard_image_le fin).trans le⟩)
  by_cases low : T^3≤J^(5/2:ℝ)
  · rw [min_eq_left low,mul_one] at *
    exact upperS.weaken (mul_le_mul_of_nonneg_right ca (by positivity))
  · rw [min_eq_right (le_of_not_ge low)]
    exact upperJ.weaken (by
      calc b*J^(5/2:ℝ)*4 = (4*b)*J^(5/2:ℝ) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right cb (by positivity))

end DimensionGrowth
