/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLineOppositeGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! Good reduction for a quadratic system with a marked plane conic in the base.
The plane, its equation, and the output multiples are quantified over
the geometric fibre. Only the original integral cubic enters the norm bound. -/
public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem minorsTransfer {R : Type} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (r : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l),
      (∀ a∈H, φ a=0 ↔ ψ a=0) → (r≤(A.map φ).rank ↔ r≤(A.map ψ).rank) := by
  let f (e : (Fin r ↪ Fin m) × (Fin r ↪ Fin n)) := (A.submatrix e.1 e.2).det
  refine ⟨Finset.univ.image f,?_⟩
  intro k l _ _ φ ψ same
  rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [show ((A.map φ).submatrix a b).det=φ ((A.submatrix a b).det) from (φ.map_det _).symm,
    show ((A.map ψ).submatrix a b).det=ψ ((A.submatrix a b).det) from (ψ.map_det _).symm]
  exact not_congr (same _ (Finset.mem_image_of_mem f (Finset.mem_univ (a,b))))

private def conicPolynomial {R : Type} [CommRing R] (A : Mat R 3) : Poly R 3 :=
  ∑ i,X i*∑ j,C (A i j)*X j

private theorem conicPolynomial_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat R 3) :
    map φ (conicPolynomial A)=conicPolynomial (A.map φ) := by simp [conicPolynomial]

private theorem frame_injective {k : Type} [Field k] {m n : ℕ}
    (L : Matrix (Fin n) (Fin m) k) (rank : m≤L.rank) : Function.Injective L.mulVecLin := by
  have sum := L.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
  exact LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp (by omega))

/-- The restrictions are equalities of quadratic forms on a rank-three
plane, including a conic which is the square of a linear form. -/
theorem markedConic_outputTests (f r : ℕ) :
    NormalOutputTests 4 f (fun _ _ M ↦ M.vanishesOnPlaneConic r) := by
  intro R _ Q
  let I := (Fin 4 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ Fin f)
  let e := Fintype.equivFin I
  let m := Fintype.card I
  let L : Matrix (Fin 4) (Fin 3) (Poly R m) := Matrix.of fun i j ↦ X (e (.inl (i,j)))
  let A : Mat (Poly R m) 3 := Matrix.of fun i j ↦ X (e (.inr (.inl (min i j,max i j))))
  let c (i : Fin f) : Poly R m := X (e (.inr (.inr i)))
  let P (i : Fin f) := onFrame L (map C (Q i))-C (c i)*conicPolynomial A
  obtain ⟨S,sur⟩ := minorsTransfer L 3
  obtain ⟨T,rank⟩ := minorsTransfer A r
  let V := Finset.univ.biUnion (fun i : Fin f ↦ (P i).support.image (P i).coeff)
  obtain ⟨W,transfer⟩ := polynomialFrame_specialization ((S∪T)∪V)
  refine ⟨W,?_⟩
  intro k l _ _ _ _ φ ψ same M N old new marked
  obtain ⟨J,B,inj,sym,rk,multiples⟩ := marked
  choose b identities using multiples
  let coordinates : I → k := Sum.elim (fun ij ↦ J.toMatrix' ij.1 ij.2)
    (Sum.elim (fun ij ↦ B ij.1 ij.2) b)
  let x : Vec k m := coordinates ∘ e.symm
  obtain ⟨y,keep⟩ := transfer k l φ ψ same x
  let α := eval₂Hom φ x
  let β := eval₂Hom ψ y
  have read (i : I) : α (X (e i))=coordinates i := by simp [α,x]
  have Lold : L.map α=J.toMatrix' := by ext i j;exact read (.inl (i,j))
  have Aold : A.map α=B := by
    ext i j
    change α (X (e (.inr (.inl (min i j,max i j)))))=_
    rw [read]
    change B (min i j) (max i j)=B i j
    rcases le_total i j with h|h
    · simp [h]
    · simpa [h] using sym.apply i j
  have cOld (i) : α (c i)=b i := read (.inr (.inr i))
  have val {E : Type} [Field E] (ρ : R →+* E) (z : Vec E m) (i : Fin f) (t : Vec E 3) :
      let ev := eval₂Hom ρ z
      eval t (map ev (P i))=eval (L.map ev *ᵥ t) (map ρ (Q i)) - ev (c i)*quad (A.map ev) t := by
    intro ev
    have base : ev.comp C=ρ := RingHom.ext fun _ ↦ eval₂_C ..
    rw [show P i=_ from rfl,map_sub,map_mul,map_C,frame_map,MvPolynomial.map_map,base,
      conicPolynomial_map,eval_sub,frame_eval,eval_mul,eval_C]
    simp [conicPolynomial,quad,dot,Matrix.mulVec,dotProduct]
  have Lfull : 3≤(L.map α).rank := by
    rw [Lold,←finrank_range_mulVecLin,LinearMap.mulVecLin_toMatrix',LinearMap.finrank_range_of_inj inj,finrank_fin_fun]
  have Ln := (sur k l α β (fun a ha ↦ keep a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))).mp Lfull
  have An := (rank k l α β (fun a ha ↦ keep a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))).mp
    (by simpa [Aold] using rk)
  have sn : (A.map β).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [A,Matrix.map_apply,Matrix.of_apply,min_comm j i,max_comm j i]
  refine ⟨(L.map β).mulVecLin,A.map β,frame_injective _ Ln,sn,An,?_⟩
  intro i
  have gone : map α (P i)=0 := MvPolynomial.funext fun t ↦ by
    rw [val,show L.map (eval₂Hom φ x)=J.toMatrix' from Lold,show A.map (eval₂Hom φ x)=B from Aold,
      show (eval₂Hom φ x) (c i)=b i from cOld i,old,J.toMatrix'_mulVec,identities,map_zero,sub_self]
  have stays := coefficientTests (P i) α β (fun a ha ↦ keep a (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa only [Finset.mem_image] using ha⟩))) gone
  refine ⟨β (c i),fun t ↦ sub_eq_zero.mp ?_⟩
  have h := val ψ y i t
  rw [←new]; change eval (L.map β *ᵥ t) (map ψ (Q i)) - β (c i)*quad (A.map β) t=0
  exact h.symm.trans (by rw [show map (eval₂Hom ψ y) (P i)=0 from stays,map_zero])

theorem planeConicFive_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (s : PlaneConicFiveRankCase) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → s.marked g → ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 → geoForm 3 (map ρ F) ∧ s.marked (map ρ F) := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 5 _ (markedConic_outputTests 5 s.minimumRank)
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  intro F T big hom width g geo family
  obtain ⟨⟨M,present,shape⟩,cod⟩ := s.data family
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo M present
  obtain ⟨v,nv,hv,cone⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro k _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',_,N,pres,_,mark⟩ := keep k ρ good.1
  refine ⟨geo',?_⟩
  cases s with
  | rankAtLeastTwo => exact ⟨N,pres,mark shape⟩
  | singularCodimThree =>
    obtain ⟨d,dim,expected⟩ := family.1
    exact ⟨⟨d,((cone k ρ good.2).2).trans dim,expected⟩,N,pres,mark shape⟩

end DimensionGrowth
