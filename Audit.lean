import ZinbielGradings

/-!
# Axioms used by the results of the paper

For every Lean name in the tables of `README.md`, grouped by the sections of the paper, `#print axioms`
lists the axioms used by its proof, including everything the proof depends on. The expected output is in
`axioms_audit.txt`. Run `lake build` first, then `lake env lean Audit.lean`.
-/

set_option format.width 200

/-! ## 1. Preliminaries -/

-- Zinbiel algebras and superalgebras (Section 1)
#print axioms ZinbielGradings.IsZinbiel
#print axioms ZinbielGradings.IsZinbielSuperalgebra

-- Null-filiform and filiform (super)algebras (Section 1)
#print axioms ZinbielGradings.IsNullFiliform
#print axioms ZinbielGradings.IsFiliform

-- The filtration Z^k (g:lem:filtration)
#print axioms ZinbielGradings.isGradedSubspace_leftPow
#print axioms ZinbielGradings.mul_mem_leftPow

-- Iterated products f_k(x) (g:lem:powers)
#print axioms ZinbielGradings.fpow_mul_fpow
#print axioms ZinbielGradings.fpow_mem

-- Gradings, their equivalence and isomorphism (g:def:equiv, (O4))
#print axioms ZinbielGradings.Grading
#print axioms ZinbielGradings.Grading.Equivalent
#print axioms ZinbielGradings.Grading.Isomorphic
#print axioms ZinbielGradings.Grading.isomorphic_pullback

-- Toral and cyclic gradings, tori (Section 1)
#print axioms ZinbielGradings.Grading.IsToral
#print axioms ZinbielGradings.Grading.IsCyclic
#print axioms ZinbielGradings.IsTorus
#print axioms ZinbielGradings.IsMaximalTorus

-- Equivalence of diagonal gradings via partitions of the basis (g:lem:partition)
#print axioms ZinbielGradings.Grading.equivalent_iff_same_partition

/-! ## 2. Null-filiform Zinbiel algebras -/

-- The algebra NF_n (g:def:nf)
#print axioms ZinbielGradings.NF
#print axioms ZinbielGradings.NF_isZinbiel
#print axioms ZinbielGradings.NF_isNullFiliform

-- Automorphisms of NF_n (g:prop:autNF)
#print axioms ZinbielGradings.NF.aut_apply_vec
#print axioms ZinbielGradings.NF.coord_fpow
#print axioms ZinbielGradings.NF.exists_aut

-- Maximal torus, N(T) = T (g:lem:NT)
#print axioms ZinbielGradings.NF.isMaximalTorus
#print axioms ZinbielGradings.NF.normalizer_torus

-- Normal form of a grading (g:lem:normal)
#print axioms ZinbielGradings.NF.exists_normal_form

-- Gradings with homogeneous e_1 (g:lem:NFhom)
#print axioms ZinbielGradings.NF.equivalent_of_homogeneous

-- Classification of gradings (n classes), all toral (g:thm:NF)
#print axioms ZinbielGradings.NF.gradings_classification
#print axioms ZinbielGradings.NF.isToral

-- The gradings of NF_5 (g:ex:n5)
#print axioms ZinbielGradings.NF.example_five

/-! ## 3. Filiform Zinbiel algebras -/

-- The algebras F_1^n, F_2^n, F_3^n (g:def:fil)
#print axioms ZinbielGradings.F1
#print axioms ZinbielGradings.F2
#print axioms ZinbielGradings.F3

-- Automorphisms (g:prop:autF)
#print axioms ZinbielGradings.F1.exists_aut_iff
#print axioms ZinbielGradings.F2.exists_aut_iff
#print axioms ZinbielGradings.F3.exists_aut_iff
#print axioms ZinbielGradings.Fil.aut_triangular

-- Normalizers of the tori (g:lem:NTfil)
#print axioms ZinbielGradings.F1.normalizer_torus
#print axioms ZinbielGradings.F2.normalizer_torus
#print axioms ZinbielGradings.F3.normalizer_torusEven
#print axioms ZinbielGradings.F3.normalizer_torusOdd

-- Maximality of the tori (Section 3)
#print axioms ZinbielGradings.F1.isMaximalTorus
#print axioms ZinbielGradings.F2.isMaximalTorus
#print axioms ZinbielGradings.F3.isMaximalTorus_even
#print axioms ZinbielGradings.F3.isMaximalTorus_odd

-- Normal form of a grading (g:lem:normalF)
#print axioms ZinbielGradings.Fil.exists_normal_form

-- Gradings of F_1^n: (n-1)(n+2)/2 classes, all toral (g:lem:F1hom, g:thm:F1)
#print axioms ZinbielGradings.F1.equivalent_of_homogeneous
#print axioms ZinbielGradings.F1.gradings_classification
#print axioms ZinbielGradings.F1.card_index
#print axioms ZinbielGradings.F1.isToral

-- Gradings of F_2^n: n-1 classes, all toral (g:lem:F2hom, g:thm:F2)
#print axioms ZinbielGradings.F2.equivalent_of_homogeneous
#print axioms ZinbielGradings.F2.gradings_classification
#print axioms ZinbielGradings.F2.isToral

-- Gradings of F_3^n (g:lem:F3hom, g:thm:F3)
#print axioms ZinbielGradings.F3.equivalent_of_homogeneous
#print axioms ZinbielGradings.F3.gradings_classification

-- Number of classes: 3m-1 for F_3^{2m}, 5m for F_3^{2m+1} (g:cor:F3count)
#print axioms ZinbielGradings.F3.card_index_even
#print axioms ZinbielGradings.F3.card_index_odd

-- Toral and cyclic gradings of F_3^n (g:prop:cyclicF3)
#print axioms ZinbielGradings.F3.isToral_even
#print axioms ZinbielGradings.F3.isCyclic_even
#print axioms ZinbielGradings.F3.isToral_iff_sameComponent
#print axioms ZinbielGradings.F3.index_isToral_iff
#print axioms ZinbielGradings.F3.card_toral
#print axioms ZinbielGradings.F3.card_not_toral
#print axioms ZinbielGradings.F3.index_not_isCyclic_iff

-- The gradings for n = 5 (g:ex:n5F)
#print axioms ZinbielGradings.F1.example_five
#print axioms ZinbielGradings.F2.example_five
#print axioms ZinbielGradings.F3.example_five

/-! ## 4. Null-filiform Zinbiel superalgebras -/

-- The superalgebra NF^s_n (g:def:nfs)
#print axioms ZinbielGradings.NFs

-- Uniqueness of NF^s_n (g:thm:superclass)
#print axioms ZinbielGradings.NFs.isNullFiliform
#print axioms ZinbielGradings.NFs.unique

-- The multiplication is forced by the superidentity (g:lem:forced)
#print axioms ZinbielGradings.lpow_mul_lpow_of_odd
#print axioms ZinbielGradings.lpow_mul_lpow_of_even

-- Automorphisms (g:prop:superaut)
#print axioms ZinbielGradings.NFs.eq_phi
#print axioms ZinbielGradings.NFs.bijOn_aut
#print axioms ZinbielGradings.NFs.aut_triangular

-- Maximal torus, N(T) = T (g:lem:superNT)
#print axioms ZinbielGradings.NFs.isMaximalTorus
#print axioms ZinbielGradings.NFs.normalizer_torus

-- Homogeneous generator (g:lem:superhom)
#print axioms ZinbielGradings.NFs.exists_homogeneous

-- Classification of gradings (n classes), all toral (g:thm:supergrad)
#print axioms ZinbielGradings.NFs.gradings_classification
#print axioms ZinbielGradings.NFs.grading_isToral
#print axioms ZinbielGradings.NFs.grading_isCyclic

-- Gradings refining the parity (g:cor:parity)
#print axioms ZinbielGradings.NFs.refinesParity_iff
#print axioms ZinbielGradings.NFs.card_refinesParity

-- The gradings of NF^s_5 (Section 4)
#print axioms ZinbielGradings.NFs.example_five

/-! ## 5. Filiform Zinbiel superalgebras -/

-- The families E, A, B, C, D (fs:def:list)
#print axioms ZinbielGradings.famE
#print axioms ZinbielGradings.famA
#print axioms ZinbielGradings.famB
#print axioms ZinbielGradings.famC
#print axioms ZinbielGradings.famD

-- They are filiform Zinbiel superalgebras (fs:lem:exist)
#print axioms ZinbielGradings.famE_isFiliform
#print axioms ZinbielGradings.famA_isFiliform
#print axioms ZinbielGradings.famB_isFiliform
#print axioms ZinbielGradings.famC_isFiliform
#print axioms ZinbielGradings.famD_isFiliform

-- Classification of filiform Zinbiel superalgebras (fs:thm:main)
#print axioms ZinbielGradings.superfiliform_classification
#print axioms ZinbielGradings.list_isFiliform

-- The associated graded superalgebra (Section 5.3)
#print axioms ZinbielGradings.Gr

-- Generators of the associated graded superalgebra (fs:lem:chainodd, fs:lem:chaineven, fs:prop:graded)
#print axioms ZinbielGradings.chain_odd
#print axioms ZinbielGradings.chain_even
#print axioms ZinbielGradings.graded_dichotomy
#print axioms ZinbielGradings.graded_caseB

-- The four-dimensional example (fs:ex:dim4)
#print axioms ZinbielGradings.dimFour_properties
#print axioms ZinbielGradings.dimFour_counterexample

-- Normal form of the products, lifting (fs:lem:normal, fs:prop:lift)
#print axioms ZinbielGradings.normal_products
#print axioms ZinbielGradings.lift_A
#print axioms ZinbielGradings.lift_B

-- Isomorphisms and representatives (fs:prop:iso, fs:cor:orbits)
#print axioms ZinbielGradings.famE_iso_iff
#print axioms ZinbielGradings.famA_iso_iff
#print axioms ZinbielGradings.famB_iso_iff
#print axioms ZinbielGradings.famC_iso_iff
#print axioms ZinbielGradings.famD_iso_iff
#print axioms ZinbielGradings.famB_representatives
#print axioms ZinbielGradings.famB_five_parameter

-- Dimensions and generators (Section 5.5)
#print axioms ZinbielGradings.superfiliform_dims
#print axioms ZinbielGradings.superfiliform_generated

-- Automorphisms (gs:lem:powers, gs:prop:diag, gs:prop:psi)
#print axioms ZinbielGradings.SFil.lpow_mul_lpow
#print axioms ZinbielGradings.SFil.aut_diag
#print axioms ZinbielGradings.SFil.aut_triangular
#print axioms ZinbielGradings.SFil.exists_psi

-- Normal form of a grading (gs:thm:normal)
#print axioms ZinbielGradings.SFil.exists_normal_form

-- Classification of gradings (gs:thm:main)
#print axioms ZinbielGradings.SFil.gradings_classification
#print axioms ZinbielGradings.SFil.exists_grading_of_mem_codes
#print axioms ZinbielGradings.SFil.equivalent_iff_code

-- Numbers of classes (gs:thm:main)
#print axioms ZinbielGradings.SFil.Case.ncard_codes_A
#print axioms ZinbielGradings.SFil.Case.ncard_codes_B
#print axioms ZinbielGradings.SFil.Case.ncard_codes_C
#print axioms ZinbielGradings.SFil.Case.ncard_codes_D_even
#print axioms ZinbielGradings.SFil.Case.ncard_codes_D_odd
#print axioms ZinbielGradings.SFil.Case.ncard_codes_E
#print axioms ZinbielGradings.SFil.Case.ncard_codes_F
#print axioms ZinbielGradings.SFil.Case.ncard_codes_G

-- Maximal tori and toral gradings (gs:thm:toral)
#print axioms ZinbielGradings.SFil.isMaximalTorus_torus
#print axioms ZinbielGradings.SFil.isToral_iff
#print axioms ZinbielGradings.SFil.isToral_of_case
#print axioms ZinbielGradings.SFil.isToral_iff_trivial

-- The gradings of D^6_{0,1} (Section 5.8)
#print axioms ZinbielGradings.SFil.D6_classification
#print axioms ZinbielGradings.SFil.D6_isToral_iff

/-! ## Summary tables -/

-- Dimensions of the automorphism groups (g:tab:summary)
#print axioms ZinbielGradings.NF.groupDim_aut
#print axioms ZinbielGradings.F1.groupDim_aut
#print axioms ZinbielGradings.F2.groupDim_aut
#print axioms ZinbielGradings.F3.groupDim_aut_even
#print axioms ZinbielGradings.F3.groupDim_aut_odd
#print axioms ZinbielGradings.NFs.groupDim_aut

-- Isomorphism types of T and N(T) (g:tab:summary)
#print axioms ZinbielGradings.NF.torus_equiv
#print axioms ZinbielGradings.F1.torus_equiv
#print axioms ZinbielGradings.F2.torus_equiv
#print axioms ZinbielGradings.F3.torusEven_equiv
#print axioms ZinbielGradings.F3.torusOdd_equiv
#print axioms ZinbielGradings.NFs.torus_equiv
#print axioms ZinbielGradings.F3.normalizer_torusOdd_equiv

-- Maximal tori of the filiform superalgebras (gs:tab:summary)
#print axioms ZinbielGradings.SFil.Case.torusSub_A_equiv
#print axioms ZinbielGradings.SFil.Case.torusSub_equiv

-- Numbers of toral and non-toral classes (gs:tab:summary)
#print axioms ZinbielGradings.SFil.Case.ncard_toral_D_odd
#print axioms ZinbielGradings.SFil.Case.ncard_toral_E
#print axioms ZinbielGradings.SFil.Case.ncard_toral_F
#print axioms ZinbielGradings.SFil.Case.ncard_toral_G
