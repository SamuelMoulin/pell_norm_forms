/*
 * generateur_certificats.gp – Paper 01
 * Reads candidate indices k from "candidates_prp.txt" (one per line),
 * computes D_k = P_k^2 - 2 via the Pell sequence, and produces ECPP certificates.
 */

default(parisize, 12000000000);

/* Pell numbers via fast doubling */
pell(k) = {
    my(a = [1,0; 0,1], m = [2,1; 1,0], n = k);
    while(n,
        if(n % 2, a *= m);
        m *= m;
        n \= 2;
    );
    a[2,1];   /* P_k */
}

/* Main loop: read file and certify each D_k */
{
    my(k_list = readvec("candidates_prp.txt"), errors = 0);
    for(i = 1, #k_list,
        my(k = k_list[i]);
        iferr(
            my(P = pell(k));
            my(D = P^2 - 2);
            my(cert = primecert(D));
            my(fname = Str("ECPP_k_", k, ".cert"));
            write(fname, cert);
            print(fname);
        ,
            E,
            print(Str("ERR_", k, " : ", E));
            errors++;
        );
    );
    if(errors, quit(1), quit(0));
}