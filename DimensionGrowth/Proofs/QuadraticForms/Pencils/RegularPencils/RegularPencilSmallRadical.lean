/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilTangentRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSmallRadicalCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The one-dimensional active radical in the regular quotient count in eight effective variables gives the
original seven-width divisor estimate whenever its preimage has
relative Plücker height at most a fixed multiple of B squared. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- When S is the unique maximal space of its dimension, it contains
the full vertex. Every vertex direction also annihilates every Hessian. -/
theorem pencilTangentRadical_containsVertex {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (zero : ∀ x∈S, eval x F=0)
    (maximal : ∀ U : Submodule k (Vec k n), S≤U → (∀ x∈U, eval x F=0) → U=S) :
    kernelSpace F≤pencilTangentRadical F S := by
  apply Submodule.span_le.mpr
  intro v hv
  let U := S ⊔ k ∙ v
  have eq : U=S := maximal U le_sup_left (by
    rintro x hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact (eval_add_vertex F hv z a).trans (zero z hz))
  have vs : v∈S := eq ▸ (show v∈U from Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  have vh : v∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
  refine (mem_pencilTangentRadical F S v).mpr ⟨vs,fun s _ ↦ ?_⟩
  rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom,show cubicHessianMap F v=0 from vh,zero_mulVec]

/-- The common tangent radical descends with the full original vertex.
Its dimension is the vertex dimension plus that of the active common radical. -/
theorem regularModRadical_groundRadical_of_space {m : ℕ} (hm : 5≤m) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (P : Pencil (Alg k) m) (eff : effective F=m+2) (model : P.hasModel (geometric F))
    (minimum : P.minRank 3) (regular : P.regularModRadical) (S : Submodule k (Vec k n)) (rank : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (unique : ∀ U : Submodule (Alg k) (Vec (Alg k) n), n≤finrank (Alg k) U+2 →
      (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S) :
    ∃ A : Submodule k (Vec k n), baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
      kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧ finrank k A+(m+2)=n+finrank (Alg k) P.commonRadical := by
  let G := geometric F
  let V := baseSpace S
  let D := pencilTangentRadical G V
  let A := planeFieldPoints k D
  have descent : baseSpace A=D := pencilTangentRadical_descends F S
  have eRank : finrank (Alg k) V+2=n := by rw [baseSpace_finrank,rank]
  have verts : kernelSpace G≤D := pencilTangentRadical_containsVertex (hom.map _) V van (fun U sub ↦
    unique U ((Nat.add_le_add_right (Submodule.finrank_mono sub) 2).trans_eq' eRank))
  let ι := algebraMap k (Alg k)
  refine ⟨A,descent,?_,?_,?_⟩
  · apply Submodule.span_le.mpr
    intro v hv
    have lifted : extendVec ι v∈vertex G := by
      change polar (map ι F) (extendVec ι v)=0
      have h := congrArg (map ι) (show polar F v=0 from hv)
      simpa only [G,geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,
        extendVec,Function.comp_apply,map_zero] using h
    exact verts (Submodule.subset_span lifted)
  · intro v hv
    let x := extendVec ι v
    obtain ⟨inside,rad⟩ := (mem_pencilTangentRadical G V x).mp (show x∈D from hv)
    have sing := (cubicHessian_self_zero_iff (hom.map ι) x).mp (rad x inside)
    have val (p : Poly k n) (h : eval x (map ι p)=0) : eval v p=0 :=
      ι.injective ((MvPolynomial.map_eval ι v p).trans (h.trans ι.map_zero.symm))
    exact ⟨val F sing.1,fun i ↦ val (pderiv i F) (by rw [←pderiv_map]; exact sing.2 i)⟩
  obtain ⟨R,onto,values⟩ := model
  let T := ((LinearMap.snd (Alg k) (Vec (Alg k) m) (Vec (Alg k) 2)).comp R).ker
  obtain ⟨tSize,tVan,_⟩ := P.regularModRadical_space_original hm R onto values ((effective_baseChange F).trans eff) minimum regular
  have same : T=V := unique T tSize.ge tVan
  have dims := P.tangentRadical_dimension (hom.map ι) R onto values
  change finrank (Alg k) (pencilTangentRadical G T)=_ at dims
  rw [same,show pencilTangentRadical G V=baseSpace A from descent.symm,baseSpace_finrank] at dims
  have source := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at source
  omega

/-- The radical over the ground field for the specified descended tangent space. -/
theorem sixActive_groundRadical_of_space (F : Poly k n) (hom : F.IsHomogeneous 3)
    (present : pencilCase F 6 sixActiveRadical) (S : Submodule k (Vec k n)) (rank : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (unique : ∀ U : Submodule (Alg k) (Vec (Alg k) n), n≤finrank (Alg k) U+2 →
      (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S) :
    ∃ A : Submodule k (Vec k n), baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
      kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧ (finrank k A+7=n ∨ finrank k A+6=n) := by
  obtain ⟨P,eff,model,minimum,active⟩ := present
  obtain ⟨A,desc,vertices,sing,dim⟩ := regularModRadical_groundRadical_of_space (by decide) F hom
    P eff model minimum (P.sixActive_regularModRadical active) S rank van unique
  refine ⟨A,desc,vertices,sing,?_⟩
  obtain ⟨_,_,_,one | two⟩ := active
  · left; omega
  · right; omega

/-- The actual K-radical, including the original vertex, is singular.
Its codimension is seven for one active direction and six for two. -/
theorem sixActive_groundRadical (F : Poly k n) (hom : F.IsHomogeneous 3)
    (present : pencilCase F 6 sixActiveRadical) :
    ∃ S A : Submodule k (Vec k n), finrank k S+2=n ∧
      baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
      kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧ (finrank k A+7=n ∨ finrank k A+6=n) := by
  obtain ⟨S,rank,van,unique⟩ := sixActive_groundSpace F present
  obtain ⟨A,rad⟩ := sixActive_groundRadical_of_space F hom present S rank van unique
  exact ⟨S,A,rank,rad⟩

/-- Only the two-active-direction case or a high one-direction radical
still needs an original count in ten and eleven coordinates. For a given
height threshold, both tests concern the descended radical itself. -/
theorem eightRegularQuotient_of_largeRadical (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (boxes : Claim.boxesAndGrid)
    (lin : Claim.resultantCount)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∃ C≥(1:ℝ), ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ pencilCase F 6 sixActiveRadical ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ∃ S A : Submodule K (Vec K n),
        finrank K S+2=n ∧ baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
        kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧
        ((finrank K A+7=n ∧ C*B^2<planeHeight A) ∨ finrank K A+6=n))) :
    Claim.eightVariableRegularQuotient := by
  apply eightRegularQuotient_of_activeCounts six low strong ind boxes
  intro K _ _ n hn top
  obtain ⟨C,one,M,radius,rest⟩ := remaining K n hn top
  have count := eightVariable_singularLineCount quotientMonomials boxes latticeMinima lin K n hn C one
  refine ⟨M,radius,(count.union rest).monoFamily ?_⟩
  rintro F B geo ⟨model,height,free⟩
  obtain ⟨S,A,dim,desc,verts,sing,dA⟩ := sixActive_groundRadical F geo.1 model
  by_cases first : finrank K A+7=n ∧ planeHeight A≤C*B^2
  · have short : shortFree F B := by
      intro v hv
      exact free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans
        (le_mul_of_one_le_left ((pow_nonneg (apply_nonneg w _) _).trans (hv.2.2 i w)) radius)⟩
    exact Or.inl ⟨model.choose_spec.1,height,short,A,verts,sing,first⟩
  · exact Or.inr ⟨model,height,free,S,A,dim,desc,verts,sing,dA.imp_left (fun d ↦
      ⟨d,lt_of_not_ge (fun h ↦ first ⟨d,h⟩)⟩)⟩

end DimensionGrowth
