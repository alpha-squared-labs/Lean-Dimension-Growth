/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The high-frequency support of the nonsplit Hermitian Segre form
in the original joined coordinates (p,v,d,w). The proportional base
has dimension five and its twist kernel has dimension five. With
zero displacement the determinant hypersurface has dimension three
and the twist kernel has dimension seven. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem hermitianSmallFibres (m n b c e s : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k] (W : Set (Vec k (m+n))) (Y : Set (Vec k m)),
      complexity W b → complexity Y c → dimAtMost Y e →
      ∃ Z : Set (Vec k (m+n)), complexity Z B ∧ dimAtMost Z (e+s:ℕ) ∧
      ∀ y ∈ Y, dimAtMost {w | Fin.append y w∈W} s → ∀ w, Fin.append y w∈W → Fin.append y w∈Z := by
  obtain ⟨q,high⟩ := largeFibreLocus_complexity m n b s
  obtain ⟨q',low⟩ := constructibleComplement_bound m q
  let h := m+n+(c+q'+c*q')
  refine ⟨b+h+b*h,?_⟩
  intro k _ _ W Y cw cy dy
  let B := Y ∩ (largeFibreLocus W s)ᶜ
  let L := LinearMap.funLeft k k (Fin.castAdd n : Fin m → Fin (m+n))
  let Z := W ∩ L ⁻¹' B
  have cz : complexity Z _ := cw.inter (complexity_linearPullback L (cy.inter (low k _ (high k W cw))))
  have proj (y : Vec k m) (w : Vec k n) : L (Fin.append y w)=y := funext (Fin.append_left y w)
  refine ⟨Z,cz,incidence_dimension_over_head (a:=e) (d:=s) Z cz Y dy (fun _ hz ↦ hz.2.1) ?_,?_⟩
  · intro y
    by_cases active : y∈B
    · exact dimAtMost_subset (fun w (h : Fin.append y w∈Z) ↦ h.1) (by simpa [largeFibreLocus] using active.2)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w (h : Fin.append y w∈Z) ↦ active (proj y w ▸ h.2))
  · intro y hy dim w hw
    exact ⟨hw,show L (Fin.append y w)∈B from (proj y w).symm ▸ ⟨hy,not_not_intro dim⟩⟩

private theorem hermitianRadialBase : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 4),
    ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 5 ∧
      ∀ (p : Vec k 4) (a : k),Fin.append p (a • M.mapValue p) ∈ Y := by
  obtain ⟨b,image⟩ := parametrizedImage_complexity 4 1 8 5 3
  refine ⟨b,?_⟩
  intro k _ _ M
  let P (i : Fin 4) : Poly k (4+1) := X (i.castAdd 1)
  let Q (i : Fin 4) := X ((0:Fin 1).natAdd 4)*rename (Fin.castAdd 1) (M.outputs i)
  let F := Fin.append P Q
  let U := (Set.univ : Set (Vec k 4))
  have cu : complexity U 5 := by
    let C : Chart k 4 := ⟨[],[]⟩
    simpa [U,C,Chart.carrier] using (Chart.complexity_carrier (U:=C) (b:=0) (by simp [C,Chart.bounded]))
  refine ⟨parametrizedImage U F,image k U F cu ?_,dimAtMost_of_affineDim_le _
    ((parametrizedImage_dimension U F).trans_eq (by rw [affineDim_univ];rfl)),?_⟩
  · intro j
    change Fin (4+4) at j
    cases j using Fin.addCases with
    | left i => simp [F,P]
    | right i =>
      rw [show F (i.natAdd 4)=Q i from Fin.append_right ..]
      exact (totalDegree_mul ..).trans (Nat.add_le_add (TauCeti.totalDegree_X_le _)
        ((totalDegree_rename_le ..).trans (M.quadratic i).totalDegree_le))
  · intro p a
    refine ⟨p,Set.mem_univ _,![a],funext fun j ↦ ?_⟩
    change Fin (4+4) at j
    cases j using Fin.addCases with
    | left i => simp [F,P]
    | right i =>
      rw [show F (i.natAdd 4)=Q i from Fin.append_right ..,Fin.append_right]
      change eval (Fin.append p ![a]) (X ((0:Fin 1).natAdd 4)*rename (Fin.castAdd 1) (M.outputs i))=a*eval p _
      rw [map_mul,eval_X,Fin.append_right,eval_rename]
      exact congrArg (fun u ↦ a*eval u (M.outputs i)) (funext (Fin.append_left p ![a]))

private theorem hermitianVertexBase {k : Type} [Field k] [IsAlgClosed k] (D : Poly k 4)
    (degree : D.totalDegree≤2) (nz : D≠0) :
    ∃ Y : Set (Vec k 8), complexity Y 15 ∧ dimAtMost Y 3 ∧ ∀ v,eval v D=0 →
      Fin.append (0:Vec k 4) v∈Y := by
  let U : Chart k 4 := ⟨List.ofFn (X : Fin 4 → Poly k 4),[]⟩
  let V : Chart k 4 := ⟨[D],[]⟩
  have hu : U.bounded 4 := by simp [U,Chart.bounded]
  have hv : V.bounded 2 := by simpa [V,Chart.bounded] using degree
  have us : U.carrier ⊆ ({0}:Set (Vec k 4)) := fun x hx ↦ funext fun i ↦
    (eval_X (f:=x) i).symm.trans (hx.1 (X i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have ds : dimAtMost U.carrier 0 := dimAtMost_zero_of_finite ((Set.finite_singleton 0).subset us)
  have dt : dimAtMost V.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 D (by simp [V])) (hypersurface_dimAtMost nz)
  refine ⟨(U.product V).carrier,Chart.complexity_carrier (Chart.bounded_meet
    (Chart.bounded_pullCoordinates hu (Fin.castAdd 4)) (Chart.bounded_pullCoordinates hv (Fin.natAdd 4))),
    U.product_dimension V ds dt,?_⟩
  intro v van
  apply (U.product_mem V _).mpr
  rw [show (Fin.append (0:Vec k 4) v ∘ Fin.castAdd 4)=0 from funext (Fin.append_left _ _),
    show (Fin.append (0:Vec k 4) v ∘ Fin.natAdd 4)=v from funext (Fin.append_right _ _)]
  simp [U,V,Chart.carrier,van]

private theorem hermitianTwistKernels {k : Type} [Field k] [Infinite k] (Q p u v : Vec k 4) :
    (Q≠0 → (∃ i j,p i*u j-p j*u i≠0) →
      dimAtMost {z : Vec k 8 | dot (front (n:=4) z) Q=0 ∧ dot (back (m:=4) z) p=0 ∧
        dot (back (m:=4) z) u=0} 5) ∧
    (v≠0 → dimAtMost {z : Vec k 8 | dot (front (n:=4) z) v=0} 7) := by
  let d := LinearMap.funLeft k k (Fin.castAdd 4 : Fin 4 → Fin 8)
  let w := LinearMap.funLeft k k (Fin.natAdd 4 : Fin 4 → Fin 8)
  let l (t : Vec k 4) := dotProductEquiv k (Fin 4) t
  have sol (t : Vec k 4) (nz : t≠0) (b : k) : ∃ z : Vec k 4, dot z t=b := by
    obtain ⟨i,ni⟩ := Function.ne_iff.mp nz
    exact ⟨Pi.single i (b/t i),(single_dotProduct ..).trans (div_mul_cancel₀ _ ni)⟩
  have dimK {m s : ℕ} (L : Vec k 8 →ₗ[k] Vec k m) (onto : Function.Surjective L) (size : m+s=8) :
      dimAtMost (L.ker : Set (Vec k 8)) s := by
    have r := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at r
    exact Or.inr ⟨_,subspace_affineDim L.ker,by exact_mod_cast (show finrank k L.ker≤s by omega)⟩
  constructor
  · rintro nQ ⟨i,j,det⟩
    let L := LinearMap.pi ![(l Q).comp d,(l p).comp w,(l u).comp w]
    have read (z : Vec k 8) : L z=![dot (front (n:=4) z) Q,dot (back (m:=4) z) p,dot (back (m:=4) z) u] := by
      funext t
      rcases (show ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 by decide) t with rfl|rfl|rfl
      · exact dotProduct_comm Q (front (n:=4) z)
      · exact dotProduct_comm p (back (m:=4) z)
      · exact dotProduct_comm u (back (m:=4) z)
    have onto : Function.Surjective L := by
      intro y
      obtain ⟨a,ha⟩ := sol Q nQ (y 0)
      let Δ := p i*u j-p j*u i
      let α := (y 1*u j-y 2*p j)/Δ
      let β := (p i*y 2-u i*y 1)/Δ
      let b : Vec k 4 := Pi.single i α + Pi.single j β
      have pairing (t : Vec k 4) : dot b t = α*t i+β*t j := by
        change (Pi.single i α + Pi.single j β) ⬝ᵥ t=_
        rw [add_dotProduct,single_dotProduct,single_dotProduct]
      refine ⟨Fin.append a b,?_⟩
      rw [read,show front (Fin.append a b)=a from funext (Fin.append_left _ _),
        show back (Fin.append a b)=b from funext (Fin.append_right _ _),ha,pairing,pairing]
      have combination (c e : k) : α*c+β*e =
          ((y 1*u j-y 2*p j)*c+(p i*y 2-u i*y 1)*e)/Δ := by dsimp only [α,β];ring
      have y1 : α*p i+β*p j=y 1 := (combination ..).trans ((div_eq_iff (show Δ≠0 from det)).mpr (by dsimp [Δ];ring))
      have y2 : α*u i+β*u j=y 2 := (combination ..).trans ((div_eq_iff (show Δ≠0 from det)).mpr (by dsimp [Δ];ring))
      rw [y1,y2]
      funext t;fin_cases t <;> rfl
    apply dimAtMost_subset _ (dimK L onto (s:=5) rfl)
    rintro z ⟨h₀,h₁,h₂⟩
    change L z=0
    rw [read,h₀,h₁,h₂]
    funext j;fin_cases j <;> rfl
  · intro nv
    let L := LinearMap.pi fun _ : Fin 1 ↦ (l v).comp d
    have read (z : Vec k 8) : L z 0=dot (front (n:=4) z) v := dotProduct_comm v (front (n:=4) z)
    have onto : Function.Surjective L := by
      intro y
      obtain ⟨a,ha⟩ := sol v nv (y 0)
      refine ⟨Fin.append a (0:Vec k 4),funext fun j ↦ ?_⟩
      obtain rfl : j=0 := Subsingleton.elim ..
      rw [read,show front (Fin.append a (0:Vec k 4))=a from funext (Fin.append_left _ _),ha]
    apply dimAtMost_subset _ (dimK L onto (s:=7) rfl)
    intro z hz
    change L z=0
    funext j
    fin_cases j
    exact (read z).trans hz

private theorem hermitianTwistEquations {k : Type} [Field k] (H : NormalForms k 4 4)
    (A : Vec k 4 →ₗ[k] Vec k 4) :
    ∃ W V : Set (Vec k 16), complexity W 20 ∧ complexity V 19 ∧
    ∀ (p v : Vec k 4) (z : Vec k 8),
      (Fin.append (Fin.append p v) z∈W ↔ dot (front (n:=4) z) (H.mapValue p)=0 ∧
        dot (back (m:=4) z) p=0 ∧ dot (back (m:=4) z) (A p)=0) ∧
      (Fin.append (Fin.append p v) z∈V ↔ dot (front (n:=4) z) v=0) := by
  let a := LinearMap.funLeft k k (Fin.castAdd 4 : Fin 4 → Fin 8)
  let b := LinearMap.funLeft k k (Fin.natAdd 4 : Fin 4 → Fin 8)
  let h := LinearMap.funLeft k k (Fin.castAdd 8 : Fin 8 → Fin 16)
  let t := LinearMap.funLeft k k (Fin.natAdd 8 : Fin 8 → Fin 16)
  let P := a.comp h
  let V := b.comp h
  let D := a.comp t
  let W := b.comp t
  let A' := A.comp P
  let coord (L : Vec k 16 →ₗ[k] Vec k 4) (i : Fin 4) := linearPullback L (X i)
  let Q (i : Fin 4) := linearPullback P (H.outputs i)
  let pair (f g : Fin 4 → Poly k 16) := ∑ i,f i*g i
  let f₁ := pair (coord D) Q
  let f₂ := pair (coord W) (coord P)
  let f₃ := pair (coord W) (coord A')
  let f₄ := pair (coord D) (coord V)
  let S : Chart k 16 := ⟨[f₁,f₂,f₃],[]⟩
  let T : Chart k 16 := ⟨[f₄],[]⟩
  have deg (L i) : (coord L i).totalDegree≤1 := (linearPullback_totalDegree_le ..).trans (TauCeti.totalDegree_X_le _)
  have pairDeg (f g : Fin 4 → Poly k 16) {a b : ℕ} (df : ∀ i,(f i).totalDegree≤a)
      (dg : ∀ i,(g i).totalDegree≤b) : (pair f g).totalDegree≤a+b :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (df i) (dg i))
  have d₁ : f₁.totalDegree≤3 := pairDeg _ _ (deg D) fun i ↦
    (linearPullback_totalDegree_le ..).trans (H.quadratic i).totalDegree_le
  have d₂ : f₂.totalDegree≤2 := pairDeg _ _ (deg W) (deg P)
  have d₃ : f₃.totalDegree≤2 := pairDeg _ _ (deg W) (deg A')
  have d₄ : f₄.totalDegree≤2 := pairDeg _ _ (deg D) (deg V)
  have sBound : S.bounded 3 := by
    simp [S,Chart.bounded,d₁,d₂.trans (by decide : 2≤3),d₃.trans (by decide : 2≤3)]
  have tBound : T.bounded 2 := by simp [T,Chart.bounded,d₄]
  refine ⟨S.carrier,T.carrier,Chart.complexity_carrier sBound,Chart.complexity_carrier tBound,?_⟩
  intro p v z
  let x := Fin.append (Fin.append p v) z
  have head {m n : ℕ} (u : Vec k m) (v : Vec k n) : front (Fin.append u v)=u := funext (Fin.append_left _ _)
  have tail {m n : ℕ} (u : Vec k m) (v : Vec k n) : back (Fin.append u v)=v := funext (Fin.append_right _ _)
  have px : P x=p := (congrArg (front (n:=4)) (head (Fin.append p v) z)).trans (head p v)
  have vx : V x=v := (congrArg (back (m:=4)) (head (Fin.append p v) z)).trans (tail p v)
  have dx : D x=front (n:=4) z := congrArg (front (n:=4)) (tail (Fin.append p v) z)
  have wx : W x=back (m:=4) z := congrArg (fun y : Vec k 8 ↦ back (m:=4) (n:=4) y) (tail (Fin.append p v) z)
  have ax : A' x=A p := congrArg A px
  have ex (L i) : eval x (coord L i)=L x i := (eval_linearPullback ..).trans (eval_X ..)
  have qx (i) : eval x (Q i)=H.mapValue p i := (eval_linearPullback ..).trans
    (congrArg (fun y ↦ eval y (H.outputs i)) px)
  change (x∈S.carrier ↔ _) ∧ (x∈T.carrier ↔ _)
  simp [S,T,Chart.carrier,f₁,f₂,f₃,f₄,pair,ex,qx,px,vx,dx,wx,ax,dot]

/-- The two high-frequency supports of the nonsplit Hermitian Segre
presentation fit in one uniformly constructible codimension-six set
before choosing the twists. The minor tests independence of the two
displacement directions in the original four input coordinates. -/
theorem segreHermitian_highSupport : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k]
    (H : NormalForms k 4 4) (A : Vec k 4 →ₗ[k] Vec k 4) (D : Poly k 4),
    D.IsHomogeneous 2 → D≠0 → ∃ Z : Set (Vec k 16), complexity Z b ∧ codimAtLeast Z 6 ∧
      (∀ p v d w : Vec k 4, H.mapValue p≠0 → (∃ i j,p i*(A p) j-p j*(A p) i≠0) →
        (∃ a : k,v=a • H.mapValue p) → dot d (H.mapValue p)=0 → dot w p=0 → dot w (A p)=0 →
        Fin.append (Fin.append p v) (Fin.append d w)∈Z) ∧
      (∀ v d w : Vec k 4,v≠0 → eval v D=0 → dot d v=0 →
        Fin.append (Fin.append (0:Vec k 4) v) (Fin.append d w)∈Z) := by
  obtain ⟨b,radial⟩ := hermitianRadialBase
  obtain ⟨c,aligned⟩ := hermitianSmallFibres 8 8 20 b 5 5
  obtain ⟨e,vertex⟩ := hermitianSmallFibres 8 8 19 15 3 7
  refine ⟨c+e,?_⟩
  intro k _ _ H A D hom nz
  obtain ⟨R,cr,dr,hr⟩ := radial k H
  obtain ⟨V,cv,dv,hv⟩ := hermitianVertexBase D hom.totalDegree_le nz
  obtain ⟨W,W₀,cw,cw₀,test⟩ := hermitianTwistEquations H A
  obtain ⟨Z,cz,dz,alignedHit⟩ := aligned k W R cw cr dr
  obtain ⟨Z₀,cz₀,dz₀,vertexHit⟩ := vertex k W₀ V cw₀ cv dv
  refine ⟨Z∪Z₀,complexity_union_add cz cz₀,Or.inr ⟨by decide,
    affineDim_le_of_dimAtMost (d:=10) (dimAtMost_union dz dz₀)⟩,?_,?_⟩
  · rintro p v d w non minor ⟨a,rfl⟩ h₁ h₂ h₃
    left
    let v := a • H.mapValue p
    have dim := (hermitianTwistKernels (H.mapValue p) p (A p) v).1 non minor
    refine alignedHit _ (hr p a) (dimAtMost_subset (fun z hz ↦ ((test p v z).1).mp hz) dim) _ ?_
    apply ((test p v (Fin.append d w)).1).mpr
    rw [show front (Fin.append d w)=d from funext (Fin.append_left _ _),
      show back (Fin.append d w)=w from funext (Fin.append_right _ _)]
    exact ⟨h₁,h₂,h₃⟩
  · intro v d w nv on pair
    right
    have dim := (hermitianTwistKernels v v v v).2 nv
    refine vertexHit _ (hv v on) (dimAtMost_subset (fun z hz ↦ ((test 0 v z).2).mp hz) dim) _ ?_
    apply ((test 0 v (Fin.append d w)).2).mpr
    rwa [show front (Fin.append d w)=d from funext (Fin.append_left _ _)]

end DimensionGrowth
