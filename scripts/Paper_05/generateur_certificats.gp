default(parisize, 12000000000);

generer_certificats(cibles) = {
    my(erreurs = 0);
    for(i=1, length(cibles),
        iferr(
            k = cibles[i];
            m = (k+1)/2;
            s_prec = 1;
            s_cour = 7;
            for(etape=2, m-1,
                s_suiv = 6*s_cour - s_prec;
                s_prec = s_cour;
                s_cour = s_suiv;
            );
            dk = (s_cour^2 - 3)/2;
            cert = primecert(dk);
            nom_fichier = Str("ECPP_k_", k, ".cert");
            write(nom_fichier, cert);
            print(nom_fichier);
        , E,
            print(Str("ERR_", cibles[i], ":", E));
            erreurs = 1;
        );
    );
    if(erreurs, quit(1), quit(0));
}

generer_certificats([83, 139, 461, 489, 555, 703, 1151, 3227, 3663]);